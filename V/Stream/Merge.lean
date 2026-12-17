import V.Stream.Sound

/-!
# A two-reader merge that emits the selected head

It suffices to show that the preference expression implements a pure
comparison on the two heads. The traversal proof covers exhaustion,
the cursor stack, emission order and the exact iteration count.
-/
namespace V.Stream.Merge
open Scalar

structure Heads where
  x : String
  y : String
  prefer : Expr
  item : String

def Heads.scan (h : Heads) := Scan.merge 0 1 h.x h.y h.prefer h.item

def Heads.agrees (h : Heads) (le : Word → Word → Bool) : Prop :=
  ∀ (f : Frame) x y, (h.prefer.eval ((f.write h.x x).write h.y y).env != 0) = le x y

def Heads.block (h : Heads) : Block :=
  .seq .skip (.scan h.scan (.seq .skip (.step (.emit (.var h.item)))))

private def visit (h : Heads) : Prog Op Frame Frame :=
  .seq (.prim (.step (.advance h.scan))) (.seq .skip (.prim (.step (.emit (.var h.item)))))

private def state (f : Frame) (xs ys : List Word) : Frame :=
  { f with cursors := (xs,ys) :: f.cursors }

private def send (f : Frame) (h : Heads) (x : Word) : Frame :=
  { f.write h.item x with output := x :: f.output }

private theorem one (h : Heads) {le} (ok : h.agrees le) (xs ys : List Word)
    (f : Frame) (s : Nat) :
    ((visit h).run sem (state f xs ys) s).1 =
      if ys.isEmpty || (!xs.isEmpty && le (xs.headD 0) (ys.headD 0)) then
        state (send f h (xs.headD 0)) xs.tail ys
      else state (send f h (ys.headD 0)) xs ys.tail := by
  unfold Heads.agrees at ok
  simp only [visit, Prog.run, Prog.thenRun, sem, Act.apply, Heads.scan, Scan.advance,
    state, ok]
  split <;> simp [send, Frame.write, Expr.eval, Expr.run, Frame.env]

private theorem visits (h : Heads) {le} (ok : h.agrees le)
    (n : Nat) (xs ys : List Word) (len : xs.length + ys.length = n) (f : Frame) (s : Nat) :
    (Prog.iter ((visit h).run sem) n (state f xs ys) s).1.output.reverse =
      f.output.reverse ++ List.merge xs ys le := by
  induction n generalizing xs ys f s with
  | zero =>
    obtain ⟨rfl, rfl⟩ : xs = [] ∧ ys = [] := by simpa using len
    simp [Prog.iter, state]
  | succ n ih =>
    simp only [Prog.iter, Prog.thenRun, one h ok]
    cases xs <;> cases ys <;> simp only [List.length_cons, List.length_nil] at len
    · omega
    · simp only [List.isEmpty, Bool.false_or, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ite_false, List.tail_cons, List.headD_cons]
      rw [ih _ _ (by simp; omega)]
      simp [send]
    · simp only [List.isEmpty, Bool.true_or, ite_true, List.tail_cons, List.headD_cons]
      rw [ih _ _ (by simp; omega)]
      simp [send]
    · simp only [List.isEmpty, Bool.false_or, Bool.not_false, Bool.true_and, List.tail_cons,
        List.headD_cons, List.cons_merge_cons]
      split <;> rw [ih _ _ (by simp; omega)] <;> simp [send]

/-- No sortedness premise is needed for exact agreement on the output. -/
theorem run (f : Func) (h : Heads) (body : f.body = h.block) {le} (ok : h.agrees le)
    (xs ys : List Word) (args : List Word) :
    (f.run [xs,ys] args).1 = List.merge xs ys le := by
  unfold Func.run Func.pass
  rw [body]
  have proof := visits h ok (xs.length + ys.length) xs ys rfl
    (f.start [xs,ys] args) ((Usage.tick 1).cells.remaining 0)
  exact proof

end V.Stream.Merge
