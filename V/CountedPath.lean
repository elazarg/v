import V.IndexGuard
import V.Scan

namespace V.Scan

/-- Any bounded forward or reverse traversal may carry receipts. This
    proof uses only the per-visit increase, including at the last visit. -/
theorem work_le {n : Nat} {σ : Type} (reverse : Bool) (stop : σ → Bool)
    (step : σ → Fin n → σ) (work : σ → Nat) (price : Nat)
    (paid : ∀ s i, work (step s i) ≤ work s + price) (s : σ) (limit : Nat) :
    work (run reverse stop step s limit) ≤ work s + min n limit * price := by
  suffices ∀ offset left (h : offset + left ≤ n),
      work (walk reverse stop step s offset left h) ≤ work s + left * price from this 0 _ _
  intro offset left
  induction left generalizing s offset with
  | zero => simp [walk]
  | succ l ih =>
    intro h
    rw [walk, Nat.succ_mul]
    split
    · omega
    · refine Nat.le_trans (ih ..) ?_
      exact Nat.le_trans (Nat.add_le_add_right (paid s _) (l * price)) (by omega)

end V.Scan

namespace V.Borrow.Indexed.Path

variable {k n : Nat} {m : List Domain} {d : Domain}
    (body : Path bounded k (d :: m) Cost) (ctx : Scope bounded m n)

/-- The cursor is a scoped position in the chosen array, never a wrapping
    word. The body decides whether to continue and pays for that decision.
    The driver charges the live test and keeps the maximum callee depth. -/
private def visitAt (acc : Bool × Pass k n body.depth) (i : Fin (d.length n ctx.base)) :
    Bool × Pass k n body.depth :=
  let out := body.run (ctx.extend i) acc.2.state
  (out.val.next.isNone,
    ⟨out.val.state, acc.2.work + (1 + out.val.work), max acc.2.peak out.peak⟩)

def countedRun (s : State k n) : Pass k n body.depth :=
  (V.Scan.run false Prod.fst (visitAt body ctx) (false, ⟨s, 3, 0⟩)
    (d.length n ctx.base)).2

/-- We reserve a final test even on early termination. Empty inputs pay
    just the setup and that test. A shortened range uses its actual count. -/
theorem counted_paid (s : State k n) :
    (body.countedRun ctx s).work ≤
      3 + (d.length n ctx.base) * (1 + body.cost.eval (extent n ctx.base)) := by
  have tick (acc : Bool × Pass k n body.depth) (i : Fin (d.length n ctx.base)) :
      (visitAt body ctx acc i).2.work ≤ acc.2.work + (1 + body.cost.eval (extent n ctx.base)) :=
    Nat.add_le_add_left (Nat.add_le_add_left (body.run (ctx.extend i) acc.2.state).property _) _
  have h := V.Scan.work_le false Prod.fst (visitAt body ctx) (fun x => x.2.work) _ tick
    (false, ⟨s, 3, 0⟩) (d.length n ctx.base)
  rw [Nat.min_self] at h
  exact h

/-- Drop the cursor before the continuation. Earlier checked positions
    remain valid since both the branch and every iteration preserve length. -/
def counted {width : Nat} (body : Path bounded k (.groups d width :: m) Cost)
    (pos : 0 < width) (rest : Path bounded k m Cost) : Path bounded k m Cost :=
  let perVisit := Cost.add (.lit 1) body.cost
  let cost := Cost.add (.lit 3) (.mul .param (perVisit.groupRate width))
  ⟨.add cost rest.cost, max body.depth rest.depth, fun {n} ctx s =>
    let run := body.countedRun ctx s
    have h : run.work ≤ cost.eval (extent n ctx.base) :=
      Nat.le_trans (body.counted_paid ctx s)
        (Nat.add_le_add_left (Nat.le_trans
          (Nat.mul_le_mul_right (perVisit.eval _) (Nat.div_le_div_right (d.length_le n ctx.base)))
          (perVisit.group_paid pos _)) _)
    let out := charge run.work (rest.run ctx run.state)
      (ceiling := (Cost.add cost rest.cost).eval (extent n ctx.base))
      (Nat.add_le_add_right h _)
    ⟨out.val, out.property, maxPeak run.peak out.peak⟩⟩

end V.Borrow.Indexed.Path
