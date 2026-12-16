import V.Replacement
import V.WordLink

namespace V.Borrow.Table

/-- An optional data obligation for a particular use of a resource-compatible
    replacement. The predicate can mention every argument and the result. -/
def WordReplacement.Satisfies {f g : WordCode} (h : WordReplacement f g)
    (post : Vector Word f.params.length → Word → Prop) : Prop :=
  ∀ args, post args (g.read (args.cast h.arity.symm))

/-- Transfer a client predicate once the reference has an exact promise.
    The client need not know the replacement's formula or implementation. -/
theorem WordReplacement.transfer {f g : WordCode} (h : WordReplacement f g)
    {t : WordTerm f.params.length} (published : f.resultEq = some t)
    {post : Vector Word f.params.length → Word → Prop}
    (valid : ∀ xs, post xs (f.read xs)) : h.Satisfies post := by
  intro xs
  rw [← h.same_result published]
  exact valid xs

theorem WordReplacement.Satisfies.call {price : Nat} {f g : WordCode} {h : WordReplacement f g}
    {post : Vector Word f.params.length → Word → Prop} (ok : h.Satisfies post)
    (args : Timed (Vector Word f.params.length) price) :
    let out := args.bind fun xs => g.run (xs.cast h.arity.symm)
    post args.val out.val ∧ out.spent ≤ price + f.cost :=
  ⟨ok args.val, h.spent_le args⟩

namespace Timer

def source (guarded : Bool) : WordFn :=
  { name := "remaining", params := ["t"], budget := none,
    body := (if guarded then [.guardEq "t" 0 (some (.lit 0))] else []) ++
      [.ret (some (.bin .sub (.var "t") (.lit 1)))] }

def compile (guarded : Bool) := (WordEnv.compile {} (source guarded)).map (·.val)

private theorem resolved (g : Bool) :
    (source g).body.mapM (ArrayStmt.mapExpressions ({} : WordEnv).resolve) =
      .ok (source g).body := by
  cases g <;> simp [source, ArrayStmt.mapExpressions, Option.mapM, WordEnv.resolve,
    bind, Except.bind, pure, Except.pure, List.mapM_cons, List.mapM_nil] <;> rfl

/-- One immediate test, then either literal and return, or read, literal,
    subtraction and return. Zero saturates instead of wrapping. -/
def reference (t : Word) : Nat × Nat :=
  (t.val - 1, if t.val = 0 then 3 else 5)

def result (args : Vector Word 1) (w : Word) : Prop := w.val = args[0].val - 1

theorem receipt :
    ∃ f : WordCode, compile true = .ok f ∧ f.cost = 5 ∧
      ∃ arity : f.params.length = 1, ∀ xs : Vector Word 1,
        let out := f.run (xs.cast arity.symm)
        (out.val.val, out.spent) = reference xs[0] := by
  simp only [compile, WordEnv.compile, Std.HashMap.contains_empty, resolved]
  refine ⟨_, rfl, ?_⟩
  refine ⟨rfl, rfl, ?_⟩
  intro xs
  let zero : Word := ⟨0, by decide⟩
  let one : Word := ⟨1, by decide⟩
  let branch : Timed Word 4 :=
    if xs[0] == zero then ⟨zero, 2, by decide⟩
    else ⟨Bin.sub.evalWord xs[0] one, 4, by decide⟩
  change (branch.val.val, 0 + (1 + branch.spent)) = _
  unfold branch
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    rfl
  · rename_i h
    have nz : xs[0].val ≠ 0 := fun e => h (beq_iff_eq.mpr (Fin.ext e))
    simp only [reference, ite_eq_right nz, Bin.evalWord, one]
    have lt := xs[0].isLt
    rw [show xs[0].val + radix - 1 = xs[0].val - 1 + radix by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem satisfies :
    ∃ f : WordCode, compile true = .ok f ∧
      ∃ (arity : f.params.length = 1) (ok : WordReplacement f f),
        ok.Satisfies (fun xs => result (xs.cast arity)) := by
  obtain ⟨f, compiled, _, arity, exactRun⟩ := receipt
  refine ⟨f, compiled, arity, ⟨rfl, Nat.le_refl _, by cases f.resultCap <;> simp [preservesCap],
    preservesFormula.refl _⟩, ?_⟩
  intro xs
  exact congrArg Prod.fst (exactRun (xs.cast arity))

/-- Dropping the guard saves a tick in the grant but wraps zero.
    The resource check succeeds even though the data obligation fails. -/
theorem control :
    ∃ f g : WordCode, compile true = .ok f ∧ compile false = .ok g ∧
      ∃ (arity : f.params.length = 1) (ok : WordReplacement f g),
        WordReplacement.check f g = .ok ⟨ok⟩ ∧
        ¬ok.Satisfies (fun xs => result (xs.cast arity)) := by
  simp only [compile, WordEnv.compile, Std.HashMap.contains_empty, resolved]
  refine ⟨_, _, rfl, rfl, ?_⟩
  refine ⟨rfl, ⟨rfl, by decide, rfl, rfl⟩, rfl, ?_⟩
  intro ok
  have wrong := ok #v[⟨0, by decide⟩]
  change (0 + radix - 1) % radix = 0 - 1 at wrong
  exact (by decide : (0 + radix - 1) % radix ≠ 0 - 1) wrong

end Timer
end V.Borrow.Table
