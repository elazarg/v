import V2.Store
import V2.Potential

/-!
# A ticket issued and returned through public contracts

The first instruction of each call is paid by dispatch. The explicit ticks
account for matching an exit and wrapping a named result, including the
private wrapper for a ready ticket. All widths and free spaces are arbitrary.
-/
namespace V2.Booking

open Store
variable {T : Type}

/-- Booking provider with a private pending suffix. -/
def order (w : Nat) : Prog Op Buffer (Sum Pending Buffer) :=
  .call (.seq (.prim (.reserve w))
    (.branch (.seq (.tick 3) .inl) (.seq (.tick 2) .inr)))

def releaseTicket : Prog Op Pending Buffer :=
  .call (.seq (.tick 1) (.prim .cancel))

/-- The wrapper can only pass a successful opaque ticket to its closing call. -/
def prepareWith (ask : Prog Op Buffer (Sum T Buffer)) (close : Prog Op T Buffer) :
    Prog Op Buffer (Sum Buffer Buffer) :=
  .call (.seq ask (.branch
    (.seq (.tick 1) (.seq close (.seq (.tick 1) .inl)))
    (.seq (.tick 2) .inr)))

def prepare (w : Nat) := prepareWith (order w) releaseTicket

/-- The retry has an explicit refusal arm. A proof of spare capacity will
eliminate this arm even when no free cells remain. -/
def installWith (prep : Prog Op Buffer (Sum Buffer Buffer)) (w : Nat) (x : BitVec 32) :
    Prog Op Buffer Buffer :=
  .call (.seq prep (.seq (.tick 1) (.branch
    (.seq (.prim (.reserve w)) (.seq (.tick 1) (.branch (.prim (.fill x)) .skip)))
    .skip)))

def install (w : Nat) (x : BitVec 32) := installWith (prepare w) w x

/-- The cell component simultaneously bounds growth, overlap and progress.
It is always capped by the actual free space. -/
def limit (b : Buffer) (w s steps frames : Nat) : Usage :=
  ⟨.ofGate steps 0, .ofGate (min s (2*b.cap + w)) 0, ⟨frames, 0⟩⟩

/-- A public logical view. Clients cannot construct a ticket from its view. -/
structure View (T : Type) where
  width : T → Nat
  contents : T → List (BitVec 32)

def OrderSpec (view : View T) (w : Nat) (ask : Prog Op Buffer (Sum T Buffer)) : Prop :=
  ∀ b s, let r := ask.run sem b s
    r.2.Le (limit b w s (b.cap + w + 6) 1) ∧
    match r.1 with
    | .inl t => w ≤ view.width t ∧ view.contents t = b.data ∧ b.required w ≤ s
    | .inr out => out = b ∧ s < b.required w

def ReleaseSpec (view : View T) (close : Prog Op T Buffer) : Prop :=
  ∀ t s, let r := close.run sem t s
    r.2.Le ⟨.ofGate 2 0, .zero, ⟨1, 0⟩⟩ ∧
    view.width t ≤ r.1.spare ∧ r.1.data = view.contents t

def PrepareSpec (w : Nat) (prep : Prog Op Buffer (Sum Buffer Buffer)) : Prop :=
  ∀ b s, let r := prep.run sem b s
    r.2.Le (limit b w s (b.cap + w + 11) 2) ∧
    match r.1 with
    | .inl out => w ≤ out.spare ∧ out.data = b.data ∧ b.required w ≤ s
    | .inr out => out = b ∧ s < b.required w

def InstallSpec (w : Nat) (x : BitVec 32) (prog : Prog Op Buffer Buffer) : Prop :=
  ∀ b s, let r := prog.run sem b s
    r.2.Le (limit b w s (b.cap + 2*w + 16) 3) ∧
    if b.required w ≤ s then r.1.data = b.data ++ List.replicate w x else r.1 = b

def view : View Pending := ⟨Pending.width, fun p => p.buf.data⟩

theorem order_spec (w : Nat) : OrderSpec view w (order w) := by
  intro b s
  have fits := b.fits
  simp only [order, Prog.run, Prog.thenRun, sem]
  cases h : b.reserve w s with
  | inl t =>
    simp only [Sum.elim_inl, view]
    obtain ⟨data, width, _⟩ := Buffer.ready_spec h
    refine ⟨?_, by omega, data, (b.ready_iff w s).mp ⟨t, h⟩⟩
    have room := (b.ready_iff w s).mp ⟨t, h⟩
    simp only [Buffer.required] at room
    simp only [Buffer.reserveUsage]
    split <;> (try split) <;>
      simp [limit, Usage.Le, Usage.invoke, Usage.seq, Usage.tick, Usage.zero, Demand.Le,
        Demand.seq, Demand.ofGate, Demand.zero] <;> omega
  | inr out =>
    simp only [Sum.elim_inr]
    have bad := (b.refused_iff w s out).mp h
    refine ⟨?_, bad⟩
    have small := bad.2
    simp only [Buffer.required] at small
    simp only [Buffer.reserveUsage]
    split <;> (try split) <;>
      simp [limit, Usage.Le, Usage.invoke, Usage.seq, Usage.tick, Usage.zero, Demand.Le,
        Demand.seq, Demand.ofGate, Demand.zero] <;> omega

theorem release_spec : ReleaseSpec view releaseTicket := by
  intro p s
  refine ⟨?_, p.cancel_spare, rfl⟩
  simp [releaseTicket, Prog.run, Prog.thenRun, sem, Pending.cancelUsage, Usage.Le,
    Usage.invoke, Usage.seq, Usage.tick, Demand.Le, Demand.seq, Demand.ofGate, Demand.zero]
  omega

/-- Changing the ticket representation is allowed. Both operations must use
the same abstract width and contents. The wrapper depends only on their specs. -/
theorem prepare_substitute {v : View T} {w : Nat} {ask : Prog Op Buffer (Sum T Buffer)}
    {close : Prog Op T Buffer} (issue : OrderSpec v w ask) (giveBack : ReleaseSpec v close) :
    PrepareSpec w (prepareWith ask close) := by
  intro b s
  have issued := issue b s
  simp only [prepareWith, Prog.run, Prog.thenRun] at issued ⊢
  generalize ask.run sem b s = r at *
  obtain ⟨t | out, u⟩ := r
  · simp only [Sum.elim_inl] at issued ⊢
    obtain ⟨price, count, data, room⟩ := issued
    have done := giveBack t ((Usage.tick 1).cells.remaining (u.cells.remaining s))
    obtain ⟨charge, spare, same⟩ := done
    refine ⟨?_, Nat.le_trans count spare, same.trans data, room⟩
    refine (Usage.invoke_mono (Usage.seq_mono price (Usage.seq_mono (.refl _)
      (Usage.seq_mono charge (.refl _))))).trans ?_
    simp [limit, Usage.Le, Usage.invoke, Usage.seq, Usage.tick, Usage.zero, Demand.Le,
      Demand.seq, Demand.ofGate, Demand.zero]
    omega
  · simp only [Sum.elim_inr] at issued ⊢
    refine ⟨?_, issued.2⟩
    refine (Usage.invoke_mono (Usage.seq_mono issued.1 (.refl _))).trans ?_
    simp [limit, Usage.Le, Usage.invoke, Usage.seq, Usage.tick, Usage.zero, Demand.Le,
      Demand.seq, Demand.ofGate, Demand.zero]
    omega

theorem prepare_spec (w : Nat) : PrepareSpec w (prepare w) :=
  prepare_substitute (order_spec w) release_spec

/-- The second reservation reuses the spare slots. The installed result is
the original data followed by the requested run, or the original buffer. -/
theorem install_substitute {prep : Prog Op Buffer (Sum Buffer Buffer)} {w : Nat}
    (ok : PrepareSpec w prep) (x : BitVec 32) : InstallSpec w x (installWith prep w x) := by
  intro b s
  have prepared := ok b s
  simp only [installWith, Prog.run, Prog.thenRun] at prepared ⊢
  generalize prep.run sem b s = r at *
  obtain ⟨a | out, u⟩ := r
  · simp only [Sum.elim_inl] at prepared ⊢
    obtain ⟨price, spare, data, enough⟩ := prepared
    have fits : a.data.length + w ≤ a.cap := by
      have := a.fits
      unfold Buffer.spare at spare
      omega
    simp only [sem, Buffer.reserve, Buffer.reserveUsage, dite_eq_left fits, ite_eq_left fits,
      Sum.elim_inl, Pending.finish_data, Pending.finishUsage, ite_eq_left enough]
    refine ⟨?_, by rw [data]⟩
    refine (Usage.invoke_mono (Usage.seq_mono price (.refl _))).trans ?_
    simp [limit, Usage.Le, Usage.invoke, Usage.seq, Usage.tick, Usage.zero, Demand.Le,
      Demand.seq, Demand.ofGate, Demand.zero]
    omega
  · simp only [Sum.elim_inr] at prepared ⊢
    obtain ⟨price, same, small⟩ := prepared
    refine ⟨?_, by simpa [Nat.not_le.mpr small] using same⟩
    refine (Usage.invoke_mono (Usage.seq_mono price (.refl _))).trans ?_
    simp [limit, Usage.Le, Usage.invoke, Usage.seq, Usage.tick, Usage.zero, Demand.Le,
      Demand.seq, Demand.ofGate, Demand.zero]
    omega

theorem install_spec (w : Nat) (x : BitVec 32) : InstallSpec w x (install w x) :=
  install_substitute (prepare_spec w) x

/-- The same program also carries the published amortized bound. This proof
charges a reservation once, including the held credits, whether it succeeds or refuses. -/
theorem order_amortized (w : Nat) (b : Buffer) (s : Nat) :
    let r := (order w).run sem b s
    Amortized b.stock (r.1.elim Pending.stock Buffer.stock) r.2 (3*w + 6) w := by
  have h := b.reserve_amortized w s
  simp only [order, Prog.run, Prog.thenRun, sem]
  cases hres : b.reserve w s with
  | inl t =>
    rw [hres] at h
    exact (h.seq ((Amortized.tick t.stock 3).seq (.zero _))).invoke.weaken (by omega) (by omega)
  | inr out =>
    rw [hres] at h
    exact (h.seq ((Amortized.tick out.stock 2).seq (.zero _))).invoke.weaken (by omega) (by omega)

theorem release_amortized (p : Pending) (s : Nat) :
    let r := releaseTicket.run sem p s
    Amortized p.stock r.1.stock r.2 2 0 :=
  ((Amortized.tick _ 1).seq p.cancel_amortized).invoke

theorem prepare_amortized (w : Nat) (b : Buffer) (s : Nat) :
    let r := (prepare w).run sem b s
    Amortized b.stock (r.1.elim Buffer.stock Buffer.stock) r.2 (3*w + 11) w := by
  have h := order_amortized w b s
  simp only [prepare, prepareWith, Prog.run, Prog.thenRun] at h ⊢
  generalize (order w).run sem b s = r at *
  obtain ⟨t | out, u⟩ := r
  · have close := release_amortized t ((Usage.tick 1).cells.remaining (u.cells.remaining s))
    exact (h.seq ((Amortized.tick _ 1).seq (close.seq
      ((Amortized.tick _ 1).seq (.zero _))))).invoke.weaken (by omega) (by omega)
  · exact (h.seq ((Amortized.tick out.stock 2).seq (.zero _))).invoke.weaken (by omega) (by omega)

/-- The second install runs while a sibling's header occupies the last cell. -/
def client : Prog Op Unit (Buffer × Buffer) :=
  .seq (.prim .newBuffer) <| .seq (.prim (.push 9)) <| .seq (install 1 8) <|
    .seq .unit <| .seq (.second (.prim .newBuffer)) (.first (install 1 7))

def pool : Prog Op Unit Unit :=
  .seq client <| .seq (.first (.prim .drop)) <| .seq (.second (.prim .drop)) .ununit

theorem client_result :
    (client.run sem () 4).1.1.data = [9, 8] ∧ (client.run sem () 4).1.2.data = [] := by
  decide

theorem pool_result :
    (pool.run sem () 4).2 = ⟨⟨34, 34⟩, ⟨4, 0⟩, ⟨3, 0⟩⟩ := by
  decide

end V2.Booking
