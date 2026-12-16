import V.Owned

/- An alternative summary for sequences of reservations on one buffer.
   This study does not change the checker. -/
namespace V.Owned.ReserveStudy

/-- Width counts requested slots, including attempts that fail.
    Budget pays for amortized work. A single gate can additionally need
    the whole live prefix, even on a refusal that copies nothing. -/
def Covers (f : Action Buffer Buffer) (width budget : Nat) : Prop :=
  ∀ b space, let r := f.run b space
    let upper := b.data.size + width
    r.out.data.size ≤ upper ∧
    r.out.capacity ≤ max b.capacity (2 * upper) ∧
    b.capacity + r.peak ≤ max b.capacity (3 * upper) ∧
    r.work + r.out.potential ≤ budget + b.potential ∧
    r.need ≤ budget + b.potential + upper

theorem Covers.seq {f g : Action Buffer Buffer} {w x p q : Nat}
    (a : Covers f w p) (b : Covers g x q) : Covers (f.seq g) (w + x) (p + q) := by
  intro buf space
  let u := f.run buf space
  let free := cells buf + space - cells u.out
  let v := g.run u.out free
  obtain ⟨len, cap, peak, work, need⟩ := a buf space
  obtain ⟨len', cap', peak', work', need'⟩ := b u.out free
  have paid : u.need = u.work + u.give := by simpa [held] using u.balance
  change v.out.data.size ≤ _ ∧ v.out.capacity ≤ _ ∧
    buf.capacity + max u.peak (cells u.out + v.peak - cells buf) ≤ _ ∧
    u.work + v.work + v.out.potential ≤ _ ∧ u.need + (v.need - u.give) ≤ _
  simp only [cells]
  unfold v free u at *
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem Covers.call {f : Action Buffer Buffer} {w p : Nat}
    (a : Covers f w p) : Covers f.call w (p + 1) := by
  intro b space
  obtain ⟨len, cap, peak, work, need⟩ := a b space
  refine ⟨len, cap, peak, ?_, ?_⟩
  · change 1 + (f.run b space).work + (f.run b space).out.potential ≤ _
    omega
  · change 1 + (f.run b space).need ≤ _
    omega

/-- A successful fill or cancellation and a refused request all fit the
    same bound. No assumption about the amount of free space is needed. -/
def attempt (n : Nat) (value : Option Word) : Action Buffer Buffer :=
  (reserve n).seq (match value with | some x => resolve x | none => release)

theorem attempt_covers (n : Nat) (value : Option Word) :
    Covers (attempt n value) n (2 + 3*n) := by
  intro b space
  have fits := b.fits
  simp only [attempt, Action.seq]
  generalize hr : (reserve n).run b space = r
  by_cases spare : b.data.size + n ≤ b.capacity
  · simp [reserve, spare] at hr
    subst r
    cases value <;>
      simp [resolve, release, Action.branch, finish, cancel, Receipt.seq, Receipt.credit,
        Credit.seq, Credit.request, cells, Buffer.potential] <;> omega
  by_cases room : max (b.data.size + n) (2 * b.capacity) ≤ space <;>
    simp [reserve, spare, room] at hr <;> subst r <;> cases value <;>
    simp [resolve, release, Action.branch, Action.skip, finish, cancel, Receipt.seq,
      Receipt.credit, Credit.seq, Credit.request, cells, Buffer.potential] <;> omega

/-- Each level calls the previous action twice. -/
def twice (base : Action Buffer Buffer) : Nat → Action Buffer Buffer
  | 0 => base
  | i+1 => let f := (twice base i).call
           f.seq f

theorem twice_covers {f : Action Buffer Buffer} {w p : Nat} (h : Covers f w p) (i : Nat) :
    Covers (twice f i) (2^i * w) (2^i * p + 2*(2^i - 1)) := by
  induction i with
  | zero => simpa [twice]
  | succ i ih =>
    have positive : 0 < 2^i := Nat.pow_pos (by decide)
    have combine := ih.call.seq ih.call
    have width : 2^(i+1) * w = 2^i * w + 2^i * w := by
      rw [Nat.pow_succ, Nat.mul_comm (2^i) 2, Nat.mul_assoc, Nat.two_mul]
    have cost : 2^(i+1) * p + 2*(2^(i+1) - 1) =
        (2^i * p + 2*(2^i - 1) + 1) + (2^i * p + 2*(2^i - 1) + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (2^i) 2, Nat.mul_assoc]
      omega
    rw [twice, width, cost]
    exact combine

/-- Forget the length and potential only at the public boundary.
    The four right sides fit the existing affine grammar. -/
theorem Covers.affine {f : Action Buffer Buffer} {w p : Nat} (h : Covers f w p)
    (b : Buffer) (space : Nat) :
    let r := f.run b space
    let c := b.capacity
    r.out.capacity ≤ c + (c + 2*w) ∧
    r.peak ≤ 2*c + 3*w ∧
    r.need ≤ p + 2*c + w ∧
    r.need ≤ r.give + (p + c) := by
  obtain ⟨_, cap, peak, work, need⟩ := h b space
  have fits := b.fits
  have potential : b.potential ≤ b.capacity := by unfold Buffer.potential; omega
  have balance : (f.run b space).need = (f.run b space).work + (f.run b space).give := by
    simpa [held] using (f.run b space).balance
  exact ⟨by omega, by omega, by omega, by omega⟩

end V.Owned.ReserveStudy
