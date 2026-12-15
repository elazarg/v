import V.Borrow

namespace V.Borrow.Program

/-- Bind the result of a fallible call before entering a fixed-length continuation.
On refusal return the original buffer immediately. -/
def bind {j k : Nat} {s r : Bool} (callee : Program j s) (dest : Tail.Destination k s)
    (cost : Nat) (pass : Vector Word k → Timed (Vector Word j) cost) (rest : Tail k false r)
    (dispatch : Nat := 1) : Program k r where
  bound := .add (.add (.lit (dispatch + cost)) callee.bound)
    ((Cost.lit 1).join (.add (.lit s.toNat) (Cost.shift 1 rest.bound)))
  spareBound := .add (.add (.lit (dispatch + cost)) callee.spareBound)
    (.add (.lit s.toNat) (Cost.shift 1 rest.bound))
  depth := max (dispatch + callee.depth) rest.depth
  run b args space :=
    let input := pass args
    let sub := callee.run b input.val space
    let success := Cost.add (.lit s.toNat) (Cost.shift 1 rest.bound)
    have subPaid := Nat.add_le_add (Nat.add_le_add_left input.paid dispatch) sub.paid
    match status : sub.result with
    | .full =>
      have paid := Nat.add_le_add subPaid (Cost.le_join_left (.lit 1) success b.data.size)
      have unchanged := sub.unchanged (by simp [status, Completion.isFull])
      ⟨.full, sub.after, (dispatch + input.spent + sub.work) + 1, sub.scratch, paid, sub.fits,
        sub.storage, sub.length, fun _ => unchanged,
        ⟨dispatch + sub.peak.val, by have := sub.peak.isLt; omega⟩⟩
    | .ok result =>
      let out := rest.run sub.after (dest.store result args) (by simp)
      have restPaid : out.work ≤ rest.bound.eval (b.data.size + 1) :=
        Nat.le_trans out.paid (Cost.eval_mono rest.bound sub.length.2)
      have sizeEq : out.after.data.size = sub.after.data.size := by
        have h := out.length
        simp only [Bool.toNat_false, Nat.add_zero] at h
        omega
      have successPaid : s.toNat + out.work ≤ success.eval b.data.size := by
        simpa only [success, Cost.eval, Cost.eval_shift] using Nat.add_le_add_left restPaid s.toNat
      have paid := Nat.add_le_add subPaid
        (Nat.le_trans successPaid (Cost.le_join_right (.lit 1) success b.data.size))
      ⟨.ok out.result, out.after, (dispatch + input.spent + sub.work) + (s.toNat + out.work), sub.scratch,
        paid, by rw [out.capacity]; exact sub.fits, by rw [out.capacity]; exact sub.storage,
        by rw [sizeEq]; exact sub.length,
        by simp [Completion.isFull],
        ⟨max (dispatch + sub.peak.val) out.peak.val, by have := sub.peak.isLt; have := out.peak.isLt; omega⟩⟩

  sparePaid b args space room := by
    have subPaid := Nat.add_le_add (Nat.add_le_add_left (pass args).paid dispatch)
      (callee.sparePaid b (pass args).val space room)
    dsimp only
    split
    · rename_i status
      have ok := (callee.spare b (pass args).val space room).1
      simp [Outcome.full, status, Completion.isFull] at ok
    · rename_i result _
      let sub := callee.run b (pass args).val space
      let out := rest.run sub.after (dest.store result args) (by simp)
      have restPaid := Nat.le_trans out.paid (Cost.eval_mono rest.bound sub.length.2)
      simpa only [Cost.eval, Cost.eval_shift] using
        Nat.add_le_add subPaid (Nat.add_le_add_left restPaid s.toNat)
  spare b args space room := by
    have sub := callee.spare b (pass args).val space room
    dsimp only at sub ⊢
    split
    · rename_i status
      simp [Outcome.full, status, Completion.isFull] at sub
    · rename_i result _
      exact ⟨rfl, (rest.run _ (dest.store result args) (by simp)).capacity.trans sub.2.1,
        sub.2.2⟩

end V.Borrow.Program
