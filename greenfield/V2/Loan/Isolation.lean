import V2.Loan.Program

/-!
# Isolation of subloans

A fresh scope can change the target only before its visible endpoint. This
holds even for a hand-built block, irrespective of source elaboration.
-/

namespace V2.Loan

variable {len : Nat}

structure Preserved (s t : State len) : Prop where
  span : t.span = s.span
  readers : t.readers = s.readers
  outside : ∀ (i : Nat) (hi : i < len), s.span ≤ i → t.data[i] = s.data[i]

namespace Preserved

variable {s t u : State len}

theorem refl (s : State len) : Preserved s s := ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem trans (a : Preserved s t) (b : Preserved t u) : Preserved s u :=
  ⟨b.span.trans a.span, b.readers.trans a.readers, fun i hi le =>
    (b.outside i hi (a.span.symm ▸ le)).trans (a.outside i hi le)⟩

private theorem write (s : State len) (i : Nat) (x : Scalar.Word) : Preserved s (s.write i x) := by
  unfold State.write
  split
  · refine ⟨rfl, rfl, fun j hj le => ?_⟩
    exact Vector.getElem_setIfInBounds_ne hj (by omega)
  · exact refl _

private theorem act (s : State len) (a : Action) : Preserved s (s.act a) := by
  cases a with
  | store => exact write _ _ _
  | swap => exact (write _ _ _).trans (write _ _ _)
  | _ => exact ⟨rfl, rfl, fun _ _ _ => rfl⟩

private theorem advance (s : State len) (l : Loop) : Preserved s (s.advance l) := by
  cases hs : l.src <;> cases hm : l.mode <;> simp only [State.advance, hs, hm]
  all_goals try (split <;> exact ⟨rfl, rfl, fun _ _ _ => rfl⟩)
  rename_i key _ _
  have h := write s s.cursor.pos (s.env key)
  split <;> exact ⟨h.span, h.readers, h.outside⟩

end Preserved

namespace Block

def Isolated (p : Program len) : Prop := ∀ s k, Preserved s (p.run sem s k).1

private theorem Isolated.seq {x y : Program len} (a : Isolated x) (b : Isolated y) :
    Isolated (x.seq y) :=
  fun s k => (a s k).trans (b _ _)

private theorem Isolated.skip : Isolated (.skip : Program len) := fun _ _ => .refl _

private def Split (test : Op len (State len) (Sum (State len) (State len))) :=
  ∀ s k, (sem test s k).1.elim (Preserved s) (Preserved s)

private theorem Split.active : Split (.active (len := len)) := by
  intro s k
  simp only [sem]
  split <;> exact Preserved.refl _

private theorem Split.test (t : Test) : Split (.test (len := len) t) := by
  intro s k
  cases t <;> simp only [sem, State.test] <;> split <;>
    exact ⟨rfl, rfl, fun _ _ _ => rfl⟩

private theorem Split.visit (l : Loop) : Split (.visit (len := len) l) := by
  intro s k
  cases hm : l.mode <;> simp only [sem, State.visit, hm] <;>
    split <;> (try split) <;> exact ⟨rfl, rfl, fun _ _ _ => rfl⟩

private theorem Isolated.choose {x y : Program len}
    {test : Op len (State len) (Sum (State len) (State len))}
    (splitter : Split test) (a : Isolated x) (b : Isolated y) :
    Isolated (.seq (.prim test) (.branch x y)) := by
  intro s k
  have h := splitter s k
  simp only [Prog.run, Prog.thenRun]
  cases hb : (sem test s k).1 <;> rw [hb] at h
  · exact Preserved.trans h (a _ _)
  · exact Preserved.trans h (b _ _)

private theorem Isolated.loop {x : Program len} (h : Isolated x) (n : Nat) :
    Isolated (.loop n x) := by
  intro s k
  simp only [Prog.run]
  induction n generalizing s k with
  | zero => exact .refl _
  | succ n ih => exact (h s k).trans (ih _ _)

/-- Every block leaves readers and the hidden suffix of the target unchanged.
A call can shrink the accessible prefix but cannot enlarge it. -/
theorem isolated (p : Block) (len n : Nat) : Isolated (p.compile len n) := by
  induction p with
  | skip => exact .skip
  | act a => exact fun s _ => Preserved.act s a
  | seq _ _ a b => exact a.seq (.choose .active b .skip)
  | branch t _ _ a b => exact .choose (.test t) a b
  | partition q =>
    intro s k
    rw [partition_run]
    exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
  | loop l body ih =>
    have step : Isolated (.prim (.advance l) : Program len) := fun s _ => Preserved.advance s l
    have h := (Isolated.choose (.visit l) (ih.seq step) .skip).loop (l.limit.eval n)
    intro s k
    have h' := h (s.startLoop l).1 ((Usage.tick l.setup).cells.remaining k)
    exact ⟨h'.span, h'.readers, h'.outside⟩
  | inlineCall c body ih =>
    intro s k
    have h := ih (s.enter c).1 ((Usage.tick (c.args.cost + 1)).cells.remaining k)
    simp only [compile, Prog.run, Prog.thenRun, sem, State.leave]
    split <;> exact ⟨rfl, rfl, fun i hi le =>
      h.outside i hi (Nat.le_trans (Nat.min_le_right _ _) le)⟩

end Block
end V2.Loan
