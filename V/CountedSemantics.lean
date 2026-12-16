import V.IndexChecker

namespace V.Borrow.Indexed.Counted

variable {k d n : Nat}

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
  suffices ∀ (left work : Nat) (h : left ≤ n / d) (s : State k n),
      Block.go body.action s work left h =
        ((List.finRange (n / d)).drop (n / d - left)).foldl (visit body) (s, work + 1) by
    simpa [Block.scan, execute] using this (n / d) 2 (Nat.le_refl _) s
  intro left
  induction left with
  | zero =>
    have done : (List.finRange (n / d)).length ≤ n / d := by simp
    simp [Block.go, List.drop_of_length_le done]
  | succ left ih =>
    intro work h s
    have live : n / d - (left + 1) < (List.finRange (n / d)).length := by
      rw [List.length_finRange]
      omega
    rw [Block.go, List.drop_eq_getElem_cons live, List.foldl_cons, List.getElem_finRange]
    dsimp only
    rw [ih, show n / d - (left + 1) + 1 = n / d - left by omega]
    simp only [visit, ← body.agrees, Nat.add_right_comm work 1]
    rfl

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
  suffices ∀ (left work : Nat) (h : left ≤ n / d) (s : State k n),
      body.go s work left h =
        (((List.finRange (n / d)).drop (n / d - left)).foldl step s,
          work + left * (1 + ticks + 1) + 1) by
    simpa [Block.scan, interpret] using this (n / d) 2 (Nat.le_refl _) s
  intro left
  induction left with
  | zero =>
    have done : (List.finRange (n / d)).length ≤ n / d := by simp
    simp [Block.go, List.drop_of_length_le done]
  | succ left ih =>
    intro work h s
    have live : n / d - (left + 1) < (List.finRange (n / d)).length := by
      rw [List.length_finRange]
      omega
    rw [Block.go, List.drop_eq_getElem_cons live, List.foldl_cons, List.getElem_finRange]
    dsimp only
    rw [ih, (agree s _).1, (agree s _).2,
        show n / d - (left + 1) + 1 = n / d - left by omega, Nat.succ_mul]
    exact Prod.ext rfl (by dsimp; omega)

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
end V.Borrow.Indexed.Counted
