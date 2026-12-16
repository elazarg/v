import V.IndexGuard

namespace V.Borrow.Indexed.Path

variable {k n : Nat} {m : List Domain} {d : Domain}
    (body : Path bounded k (d :: m) Cost) (ctx : Scope bounded m n)

/-- The cursor is a scoped position in the chosen array. Reserve a
    final test even on early termination and one live test per visit. -/
def countedRun (s : State k n) : Pass k n body.depth :=
  body.traverse (fun i : Fin (d.length n ctx.base) => ctx.extend (d := d) i) 3 1 s

theorem counted_paid (s : State k n) :
    (body.countedRun ctx s).work ≤
      3 + (d.length n ctx.base) * (1 + body.cost.eval (extent n ctx.base)) :=
  body.traverse_paid (fun i : Fin (d.length n ctx.base) => ctx.extend (d := d) i)
    3 1 s _ (fun _ => Nat.le_refl _)

/-- Only the grouped range needs a rounding argument. -/
def countedScan {width : Nat} (body : Path bounded k (.groups d width :: m) Cost)
    (pos : 0 < width) : Scan k m where
  cost := .add (.lit 3) (.mul .param ((Cost.add (.lit 1) body.cost).groupRate width))
  depth := body.depth
  run ctx := body.countedRun ctx
  paid {n} ctx s := by
    let perVisit := Cost.add (.lit 1) body.cost
    exact Nat.le_trans (body.counted_paid ctx s)
      (Nat.add_le_add_left (Nat.le_trans
        (Nat.mul_le_mul_right (perVisit.eval _) (Nat.div_le_div_right (d.length_le n ctx.base)))
        (perVisit.group_paid pos _)) _)

def counted {width : Nat} (body : Path bounded k (.groups d width :: m) Cost)
    (pos : 0 < width) (rest : Path bounded k m Cost) : Path bounded k m Cost :=
  (body.countedScan pos).before rest

end V.Borrow.Indexed.Path
