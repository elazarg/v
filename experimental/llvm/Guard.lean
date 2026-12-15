import V.Parser
import V.ArrayChecker

namespace Guard
open V V.Borrow

/-- Two tests of the same unmodified argument, followed by return x. -/
structure Guards where
  key : Word
  first : Word
  shadowed : Word

structure Select where
  key : Word
  first : Word

def Guards.body (g : Guards) (arg : String) (twice : Bool) : List ArrayStmt :=
  [.guardEq arg g.key.val (some (.lit g.first.val))] ++
  (if twice then [.guardEq arg g.key.val (some (.lit g.shadowed.val))] else []) ++
  [.ret (some (.var arg))]

def lower (arg : String) : (body : List ArrayStmt) →
    Except String {g : Guards // g.body arg true = body}
  | [.guardEq x a (some (.lit u)), .guardEq y b (some (.lit v)), .ret (some (.var z))] => do
    if h : x = arg ∧ y = arg ∧ z = arg ∧ a = b then
      if fits : a < radix ∧ u < radix ∧ v < radix then
        return ⟨⟨⟨a, fits.1⟩, ⟨u, fits.2.1⟩, ⟨v, fits.2.2⟩⟩, by
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rfl⟩
      throw "guard literal exceeds i32"
    throw "expected repeated guard on unchanged argument"
  | _ => .error "expected two literal guards and return of argument"

/-- High bits distinguish returning through a guard from falling through,
    even when both would produce the same low word. -/
def Guards.packed (g : Guards) (x : Word) :=
  if x == g.key then radix + g.first.val
  else if x == g.key then 2 * radix + g.shadowed.val
  else x.val

def Select.packed (s : Select) (x : Word) :=
  if x == s.key then radix + s.first.val else x.val

def Guards.tail (g : Guards) (twice : Bool) : Tail 1 false true :=
  let fallback := Tail.exit (.immediate fun args => args[0])
  Tail.guardEq 0 g.key (.immediate fun _ => g.first)
    (if twice then Tail.guardEq 0 g.key (.immediate fun _ => g.shadowed) fallback else fallback)

structure Receipt where
  result : Completion true
  after : Buffer
  scratch : Nat
  work : Nat
  refund : Nat

def budget (twice : Bool) := if twice then 4 else 3

def Guards.run (g : Guards) (twice : Bool) (b : Buffer) (args : Vector Word 1) : Receipt :=
  let out := (g.tail twice).run b args (by simp)
  ⟨.ok out.result, out.after, 0, 0 + out.work, budget twice - (0 + out.work)⟩

def Guards.expected (g : Guards) (twice : Bool) (b : Buffer) (x : Word) : Receipt :=
  if x == g.key then ⟨.ok (.word g.first), b, 0, 3, if twice then 1 else 0⟩
  else ⟨.ok (.word x), b, 0, budget twice, 0⟩

theorem Guards.receipt (g : Guards) (twice : Bool) (b : Buffer) (args : Vector Word 1) :
    g.run twice b args = g.expected twice b args[0] := by
  cases twice <;> by_cases h : args[0] = g.key <;>
    simp [run, tail, expected, Tail.guardEq, Tail.guardReturn, Condition.eqLit, Tail.exit, Exit.immediate, Exit.word, Timed.full, budget, h]

/-- For the shipped case, also check the actual statement compiler and
    its choice of published bound. Only the baseline needs steps infer. -/
def fixture : Guards := ⟨⟨4294967295, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩⟩

def declaration (twice : Bool) : ArrayFn where
  name := "classify"
  array := "data"
  params := ["x"]
  returnsWord := true
  budget := if twice then none else some (.lit 3)
  body := fixture.body "x" twice

theorem compiled_receipt (twice : Bool) (b : Buffer) (args : Vector Word 1) (space : Nat) :
    (compile (declaration twice)).map (fun p =>
      let out := p.run b args space
      (⟨out.result, out.after, out.scratch, out.work, out.refund⟩ : Receipt)) =
        .ok (fixture.expected twice b args[0]) := by
  rw [← Guards.receipt]
  cases twice <;> rfl

def validate (g : Guards) (s : Select) (arg : String) :
    Except String {body : List ArrayStmt // body = g.body arg false ∧
      ∀ x : Word, g.packed x = s.packed x} := do
  if h : s.key = g.key then
    if k : s.first = g.first then
      return ⟨[.guardEq arg s.key.val (some (.lit s.first.val)), .ret (some (.var arg))], by
        constructor
        · rw [h, k]; rfl
        · intro x
          by_cases hit : x = g.key <;> simp [Guards.packed, Select.packed, h, k, hit]⟩
    throw "changed early return"
  throw "changed guard predicate"

def header := "source_filename = \"v\"\n\ndefine i64 @kernel(i32 %x) {\n"

def emit (g : Guards) :=
  header ++
  s!"  %a = icmp eq i32 %x, {g.key.val}\n" ++
  "  br i1 %a, label %early, label %tail\nearly:\n" ++
  s!"  ret i64 {radix + g.first.val}\ntail:\n" ++
  s!"  %b = icmp eq i32 %x, {g.key.val}\n" ++
  "  br i1 %b, label %shadowed, label %end\nshadowed:\n" ++
  s!"  ret i64 {2 * radix + g.shadowed.val}\nend:\n" ++
  "  %fallback = zext i32 %x to i64\n  ret i64 %fallback\n}\n"

/-- Only the whole, canonical SimplifyCFG output is admitted. -/
def decode (ir : String) : Except String Select := do
  let pre := "; ModuleID = '<stdin>'\n" ++ header ++ "common.ret:\n  %a = icmp eq i32 %x, "
  let mid := "\n  %fallback = zext i32 %x to i64\n  %spec.select = select i1 %a, i64 "
  let post := ", i64 %fallback\n  ret i64 %spec.select\n}\n"
  let [lhs, rhs] := ir.splitOn mid | throw "expected unflagged select"
  let some i := (lhs.dropPrefix pre).toString.toInt? | throw "expected signed guard literal"
  let some n := (rhs.dropSuffix post).toString.toNat? | throw "expected packed return"
  unless ir == pre ++ toString i ++ mid ++ toString n ++ post && -2147483648 ≤ i && i < 2147483648 do
    throw "unexpected LLVM module"
  unless radix ≤ n && n < 2 * radix do throw "changed exit tag"
  return ⟨← wordLiteral (i % (radix : Int)).toNat, ← wordLiteral (n - radix)⟩

def run (path : String) (out : System.FilePath) (candidate : Option String) : IO Unit := do
  let ⟨[], none, [], [], [f], []⟩ ← IO.ofExcept (parseModuleSource (← IO.FS.readFile path))
    | throw (IO.userError "expected a single function without imports or exports")
  let [arg] := f.params | throw (IO.userError "expected one word argument")
  let some (.lit cap) := f.budget | throw (IO.userError "expected a constant budget")
  unless f.inputs.isEmpty && f.locals.isEmpty && f.contract.isNone && f.returnsWord do
    throw (IO.userError "expected a simple word function")
  let _ ← IO.ofExcept (compile { f with budget := none })
  let ⟨g, _⟩ ← IO.ofExcept (lower arg f.body)
  let src := emit g
  IO.FS.createDir out
  IO.FS.writeFile (out / "source.ll") src
  let ir ← match candidate with
    | some file => IO.FS.readFile file
    | none => do
      let result ← IO.Process.output { cmd := "opt-21", args := #["-S", "-passes=simplifycfg", "-"] } src
      unless result.exitCode == 0 do throw (IO.userError result.stderr)
      pure result.stdout
  let s ← IO.ofExcept (decode ir)
  let body ← IO.ofExcept (validate g s arg)
  let _ ← IO.ofExcept (compile { f with body := body.val })
  let lib := s!"fn {f.name}(mut array {f.array}, word {arg}) returns word steps at_most {cap} " ++
    "{\n  if " ++ s!"{arg} == {s.key.val}" ++ " { return " ++ s!"{s.first.val};" ++ " }\n" ++
    s!"  return {arg};\n" ++ "}\n"
  IO.FS.writeFile (out / "optimized.ll") ir
  IO.FS.writeFile (out / "optimized.vlib") lib
  IO.println s!"{f.name}: 2 guards -> 1, packed exits equivalent for every word"

end Guard

def main (args : List String) : IO Unit := do
  match args with
  | [src, out] => Guard.run src out none
  | [src, out, ir] => Guard.run src out (some ir)
  | _ => throw (IO.userError "expected SOURCE.vlib NEW_DIRECTORY [CANDIDATE.ll]")
