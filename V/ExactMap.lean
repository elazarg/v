import V.CountedSemantics
import V.WordPostcondition

namespace V.Borrow.Indexed.ExactMap

open Table
variable {n : Nat}

def instructions (f : WordCode) : List IndexStmt :=
  [.load "data" (.var "i") "x",
   .store "data" (.var "i") (.invoke "transform" [.var "x"] (some f))]

def source (f : WordCode) : ArrayFn :=
  { name := "transformAll", array := "data", params := ["x"],
    budget := none, body := [.indexed "i" "data" 1 (instructions f)] }

def compiled (f : WordCode) := compileIndexed (source f) "i" 1 (by decide) (instructions f)

def applyWord (f : WordCode) (w : Word) := f.read (Vector.replicate _ w)

private def index (i : Fin (n / 1)) : Fin n := ⟨i.val, by simpa using i.isLt⟩

private def step (op : Word → Word) (s : State 1 n) (i : Fin (n / 1)) : State 1 n :=
  let j := index i
  let w := s.data[j]
  ⟨s.data.set j.val (op w) j.isLt, s.vars.set 0 w⟩

private theorem lower (f : WordCode) (arity : f.params.length = 1) :
    ∃ b : Block 1 1, compiled f = .ok b ∧ b.cost = 5 + f.cost ∧
      ∀ {n} (s : State 1 n) i, (b.run i s).val = step (applyWord f) s i := by
  cases f with
  | mk params cost run varies cap eq correct within interpret adequate =>
    match params with
    | [] => contradiction
    | _ :: _ :: _ => simp at arity
    | [arg] =>
      refine ⟨_, rfl, ?_, ?_⟩
      · change 0 + 2 + (1 + (1 + cost) + 1) = 5 + cost
        omega
      intro n s i
      let j := index i
      let loaded := s.vars.set 0 s.data[j]
      change (⟨s.data.set j.val (run #v[loaded[0]]).val j.isLt, loaded⟩ : State 1 n) =
        ⟨s.data.set j.val (run #v[s.data[j]]).val j.isLt, loaded⟩
      simp [loaded]

/-- The unvisited suffix is mapped exactly once. The prefix and all
    yet-to-be-read inputs are independent of the accumulated charge. -/
private theorem suffix (b : Block 1 1) (op : Word → Word)
    (one : ∀ (s : State 1 n) i, (b.run i s).val = step op s i)
    (s : State 1 n) (work left : Nat) (h : left ≤ n / 1) (j : Fin n) :
    (b.go s work left h).1.data[j] =
      if n - left ≤ j.val then op s.data[j] else s.data[j] := by
  induction left generalizing s work with
  | zero => simp [Block.go, Nat.not_le_of_lt j.isLt]
  | succ left ih =>
    rw [Block.go]
    dsimp only
    rw [ih, one]
    simp only [step, index, Nat.div_one]
    simp only [Nat.div_one] at h
    grind

theorem map_scan (f : WordCode) (arity : f.params.length = 1) :
    ∃ b : Block 1 1, compiled f = .ok b ∧ b.cost = 5 + f.cost ∧
      ∀ {n} (s : State 1 n), (b.scan s).1.data = s.data.map (applyWord f) := by
  obtain ⟨b, ok, cost, one⟩ := lower f arity
  refine ⟨b, ok, cost, ?_⟩
  intro n s
  apply Vector.ext
  intro i hi
  have r := suffix b _ one s 2 (n / 1) (Nat.le_refl _) ⟨i, hi⟩
  simpa [Block.scan] using r

/-- Replace the helper under a compiled load/call/store loop. All output
    elements agree and the reference rate still pays for the new scan,
    even if some individual calls actually take longer. -/
theorem replace {f g : WordCode} (h : WordReplacement f g)
    (arity : f.params.length = 1) {t : WordTerm f.params.length}
    (exactPromise : f.resultEq = some t) :
    ∃ a b : Block 1 1, compiled f = .ok a ∧ compiled g = .ok b ∧
      ∀ {n} (s : State 1 n), (a.scan s).1.data = (b.scan s).1.data ∧
        (b.scan s).2 ≤ 3 + n * a.rate := by
  obtain ⟨a, ha, ca, ma⟩ := map_scan f arity
  obtain ⟨b, hb, cb, mb⟩ := map_scan g (h.arity.trans arity)
  refine ⟨a, b, ha, hb, ?_⟩
  intro n s
  constructor
  · have eq : applyWord f = applyWord g := by
      funext w
      unfold applyWord
      rw [h.same_result exactPromise]
      congr 1
      ext
      simp
    rw [ma, mb, eq]
  · apply Nat.le_trans (b.scan_paid (by decide) s)
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    have := h.price
    simp only [Block.rate, ca, cb, Nat.div_one]
    omega

end V.Borrow.Indexed.ExactMap
