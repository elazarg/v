import V.IndexChecker

namespace V.Borrow.Indexed

variable {k d n : Nat} {m : List Domain}

/-- A local model of one repeat visit determines the state and actual
    work of the entire repeat, independent of its payment argument. -/
theorem Path.scan_model {α : Type} [Price α] (body : Path bounded k m α)
    (ctx : Scope bounded m n) (limit : Limit) (model : Core.Model (State k n) (State k n × Bool))
    (agree : ∀ x, let out := (body.run ctx x).val
      model x = ((out.state, out.next.isSome), out.work)) (s : State k n) :
    let pass := body.scan ctx limit s
    (pass.state, pass.work) = Core.Model.loop (limit.count n ctx.base) model s := by
  exact Core.Model.visits_scan model Prod.fst
    (body.visit (fun _ : Fin (limit.count n ctx.base) => ctx) 0)
    (fun x => x.2.state) (fun x => x.2.work) (by
      intro p _ i
      simp [visit, agree]) (false, ⟨s, 2, 0⟩) rfl

/-- Embed a straight-line block as a scoped body with implicit advance.
    Only the newly bound cursor is read, regardless of the outer scope. -/
def Block.scopedBody (b : Block k d) (m : List Domain) :
    Path bounded k (.groups .destination d :: m) Cost :=
  .step ⟨b.cost, fun ctx => b.run (ctx.bindings 0)⟩ (.advance fun _ => ())

/-- The optimized scan, which carries neither a break flag nor a frame
    counter, preserves every edit and tick of the general implementation. -/
theorem Block.scoped_eq (b : Block k d) (ctx : Scope bounded m n) (s : State k n) :
    let out := (b.scopedBody m).countedRun ctx s
    b.scan s = (out.state, out.work) ∧ out.peak.val = 0 := by
  let step := (b.scopedBody m).visit
    (fun i : Fin (n / d) => ctx.extend (d := .groups .destination d) i) 1
  let rel := fun (x : State k n × Nat) (y : Bool × Pass k n (b.scopedBody m).depth) =>
    y.1 = false ∧ x = (y.2.state, y.2.work) ∧ y.2.peak.val = 0
  have next : ∀ x y, rel x y → false = false → ∀ i, rel (b.visit x i) (step y i) := by
    rintro _ ⟨_, y, w, p⟩ ⟨_, rfl, _⟩ _ i
    exact ⟨rfl, Prod.ext rfl (congrArg (w + ·) (Nat.add_left_comm 1 (b.run i y).spent 1).symm),
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Fin.isLt _))⟩
  exact (V.Scan.simulation false (stop := fun _ => false) (halt := Prod.fst)
    (step := b.visit) (visit := step) rel (fun _ _ h => h.1.symm) next
    (s := (s, 3)) (t := (false, ⟨s, 3, 0⟩)) ⟨rfl, rfl, rfl⟩ (n / d)).2

theorem Block.scoped_rate (b : Block k d) (pos : 0 < d) (m : List Domain) :
    ((b.scopedBody m).countedScan pos).cost.eval n = 3 + n * b.rate := by
  change 3 + n * ((1 + (b.cost + 1) + d - 1) / d) = _
  rw [Nat.add_left_comm 1]
  rfl

namespace Counted

abbrev Body (k d : Nat) := ModeledAction k (fun n => Fin (n / d))

private def visit (body : Body k d) (acc : State k n × Nat) (i : Fin (n / d)) :
    State k n × Nat :=
  let (s, ticks) := body.model i acc.1
  (s, acc.2 + (ticks + 2))

/-- Prepay setup and the last test. The fold visits each full group in
    ascending order and charges the path actually taken by each word call. -/
def execute (body : Body k d) (s : State k n) : State k n × Nat :=
  (List.finRange (n / d)).foldl (visit body) (s, 3)

theorem scan_eq (body : Body k d) (s : State k n) :
    Block.scan body.action s = execute body s := by
  rw [Block.scan_fold, execute]
  have same : @Block.visit k d n body.action = visit body := by
    funext p i
    simp only [visit, ← body.agrees, Block.visit]
  rw [same]

/-- No per-instruction hypothesis remains for a successfully lowered block. -/
theorem compiled_scan {f : ArrayFn} {cursor : String} {pos : 0 < d}
    {ops : List IndexStmt} {body : Body f.params.length d}
    (ok : compileCounted f cursor d pos ops = .ok body) (s : State f.params.length n) :
    compileIndexed f cursor d pos ops = .ok body.action ∧
    Block.scan body.action s = execute body s ∧
    (execute body s).2 ≤ 3 + n * Block.rate body.action := by
  refine ⟨by rw [compileIndexed, ok]; rfl, scan_eq .., ?_⟩
  rw [← scan_eq]
  exact Block.scan_paid _ pos s

/-- Reference semantics for a fixed-price counted loop. Visit the ordered
    cursor list. Count setup, successful tests, advances, body operations
    and the final failed test independently of the execution. -/
def interpret (step : State k n → Fin (n / d) → State k n) (ticks : Nat)
    (s : State k n) : State k n × Nat :=
  ((List.finRange (n / d)).foldl step s, 2 + (n / d) * (1 + ticks + 1) + 1)

/-- A local state and cost comparison suffices, including for a partial
    last group of d words. No bound on the compiled body is assumed. -/
theorem adequate (body : Block k d) (step : State k n → Fin (n / d) → State k n)
    (ticks : Nat) (agree : ∀ s i, (body.run i s).val = step s i ∧
      (body.run i s).spent = ticks) (s : State k n) :
    body.scan s = interpret (d := d) step ticks s := by
  apply Prod.ext
  · rw [Block.scan_fold]
    exact (List.foldl_hom Prod.fst (g₁ := body.visit) (g₂ := step) (init := (s, 3))
      (fun p i => (agree p.1 i).1.symm)).symm
  · have work := V.Scan.invariant body.visit
      (fun j (p : State k n × Nat) => p.2 = 3 + j * (1 + ticks + 1)) (by
        intro i p h
        simp only [Block.visit, (agree p.1 i).2, Nat.succ_mul, h]
        omega) (s, 3) (by simp)
    change (body.scan s).2 = _
    simp only [Block.scan, interpret, work]
    omega

namespace PrefixSum

def instructions : List IndexStmt :=
  [.load "buf" (.var "i") "x",
   .set "total" (.bin .add (.var "total") (.var "x")),
   .store "buf" (.var "i") (.var "total")]

def source : ArrayFn :=
  { name := "prefixSum", array := "buf", params := ["total", "x"],
    budget := none, body := [.indexed "i" "buf" 1 instructions] }

/-- Read the old element before overwriting it, with modular addition. -/
def step (s : State 2 n) (i : Fin (n / 1)) : State 2 n :=
  let j : Fin n := ⟨i.val, by simpa using i.isLt⟩
  let x := s.data[j]
  let total : Word := ⟨(s.vars[0].val + x.val) % radix, Nat.mod_lt _ (by decide)⟩
  ⟨s.data.set j.val total j.isLt, (s.vars.set 1 x).set 0 total⟩

-- Address and load, two reads plus add and assignment, address and read plus store.
def ticks := 2 + 4 + 3

def compiled := compileIndexed source "i" 1 (by decide) instructions

theorem exact_scan :
    ∃ body : Block 2 1, compiled = .ok body ∧
      ∀ {n : Nat} (s : State 2 n), body.scan s = interpret (d := 1) step ticks s := by
  refine ⟨_, rfl, ?_⟩
  intro n s
  apply adequate
  intro state i
  refine ⟨?_, rfl⟩
  let j : Fin n := ⟨i.val, by simpa using i.isLt⟩
  let loaded := state.vars.set 1 state.data[j]
  let updated := loaded.set 0 (Bin.add.evalWord loaded[0] loaded[1])
  change (⟨state.data.set j.val updated[0] j.isLt, updated⟩ : State 2 n) = step state i
  simp [updated, loaded, step, j, Bin.evalWord]

end PrefixSum
end Counted
end V.Borrow.Indexed
