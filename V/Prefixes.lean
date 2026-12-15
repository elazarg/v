import V.IndexLoop

namespace V.Borrow

namespace Prefixes

variable {k : Nat}

/-- Each pass checks the loop, edits the active window, lends its
    shortened prefix and advances. The last, failed test is charged once. -/
private def rate (edit : Indexed.Block k 1) (call : Tail 0 false false) : Cost :=
  .add (.lit (3 + edit.cost)) call.bound

private def price (edit : Indexed.Block k 1) (call : Tail 0 false false) : Cost :=
  .add (.lit 3) (.mul .param (rate edit call))

private structure Scan (k n grant depth : Nat) where
  state : Indexed.State k n
  work : Nat
  peak : Fin (depth + 1)
  paid : work ≤ grant

/-- Model one allocation as a live prefix and a frozen suffix. The helper
    receives only the prefix, with no spare slot. Each step moves one word
    across the boundary. The suffix is in its final order throughout. -/
private def scan (edit : Indexed.Block k 1) (call : Tail 0 false false)
    (start : Buffer) (args : Vector Word k) :
    Scan k start.data.size ((price edit call).eval start.data.size) call.depth :=
  go start args [] 3 0 (start.data.size - 1) rfl (by simp)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
where
  go (b : Buffer) (vars : Vector Word k) (suffix : List Word)
      (work : Nat) (peak : Fin (call.depth + 1)) (left : Nat)
      (live : b.data.size - 1 = left)
      (whole : b.data.size + suffix.length = start.data.size)
      (paid : work + left * (rate edit call).eval start.data.size ≤
        (price edit call).eval start.data.size) :
      Scan k start.data.size ((price edit call).eval start.data.size) call.depth :=
    match left with
    | 0 =>
      let data : Vector Word start.data.size := ⟨b.data ++ suffix.toArray, by simpa using whole⟩
      ⟨⟨data, vars⟩, work, peak, by simpa using paid⟩
    | m + 1 => by
      let i : Fin (b.data.size / 1) := ⟨m + 1, by omega⟩
      let edited := edit.run i ⟨b.data.toVector, vars⟩
      let updated := edited.val
      let last := updated.data[m+1]'(by omega)
      let front : Buffer := ⟨updated.data.toArray.pop, m+1, by simp; omega⟩
      have len : front.data.size = m+1 := by simp [front]; omega
      let out := call.run front #v[] (by simp)
      have size : out.after.data.size = m+1 := by
        have := out.length
        simp only [Bool.toNat_false] at this
        omega
      have bound := Nat.le_trans out.paid
        (Cost.eval_mono call.bound (show front.data.size ≤ start.data.size by omega))
      exact go out.after updated.vars (last :: suffix) (work + (3 + edited.spent + out.work))
        (max peak out.peak) m (by omega) (by rw [List.length_cons]; omega) (by
          have := edited.paid
          rw [Nat.succ_mul] at paid
          simp only [rate, Cost.eval] at paid ⊢
          omega)
  termination_by structural left

end Prefixes

def Tail.prefixes {k : Nat} {room r : Bool} (edit : Indexed.Block k 1)
    (callee : Tail 0 false false) (dispatch : Nat) (rest : Tail k room r) :
    Tail k room r where
  bound := .add (Prefixes.price edit (callee.forward 0 id dispatch)) rest.bound
  depth := max (dispatch + callee.depth) rest.depth
  run b args spare :=
    let pass := Prefixes.scan edit (callee.forward 0 id dispatch) b args
    let mid : Buffer := ⟨pass.state.data.toArray, b.capacity, by simpa using b.fits⟩
    have len : mid.data.size = b.data.size := pass.state.data.size_toArray
    let out := rest.run mid pass.state.vars (by rw [len]; exact spare)
    have paid : out.work ≤ rest.bound.eval b.data.size := by rw [← len]; exact out.paid
    have peak : pass.peak.val < dispatch + callee.depth + 1 := pass.peak.isLt
    ⟨out.result, out.after, pass.work + out.work, Nat.add_le_add pass.paid paid,
      out.capacity, by rw [← len]; exact out.length,
      ⟨max pass.peak.val out.peak.val, by have := out.peak.isLt; omega⟩⟩

end V.Borrow
