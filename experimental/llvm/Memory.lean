import V.Parser
import V.ArrayChecker

namespace Memory
open V V.Borrow

/-- The checked address is frozen, even after the source overwrites x. -/
def hit (twice : Bool) : List IndexStmt :=
  [.load "data" (.var "position") "fallback"] ++
  (if twice then [.load "data" (.var "position") "x"] else []) ++
  [.store "data" (.var "position") (.bin .add (.var "fallback") (.var (if twice then "x" else "fallback")))]

def decl (twice : Bool) (budget : Option Cost) : ArrayFn where
  name := "doubleAt"
  array := "data"
  params := ["x", "fallback"]
  returnsWord := true
  budget := budget
  body := [.atIndex "position" "data" (.var "x") ((hit twice).foldr .step .done) .done,
    .ret (some (.var "fallback"))]

structure Receipt where
  result : Completion true
  after : Buffer
  scratch : Nat
  work : Nat
  refund : Nat

def price (twice : Bool) := if twice then 13 else 11

def expected (twice : Bool) (b : Buffer) (args : Vector Word 2) : Receipt :=
  if h : args[0].val < b.data.size then
    let old := b.data[args[0].val]
    ⟨.ok (.word old), b.write _ (Bin.add.evalWord old old) h, 0, price twice, 0⟩
  else
    ⟨.ok (.word args[1]), b, 0, 4, price twice - 4⟩

open Indexed

def guard (twice : Bool) : Indexed.Guard 2 :=
  let loc : Indexed.Location (Scope bounded [.destination]) := ⟨1, fun ctx => ctx.bindings 0⟩
  let write : Path bounded 2 [.destination] Cost :=
    .step (.store loc (fun v => .full (Bin.add.evalWord v[1] (if twice then v[0] else v[1])) 3))
      Guard.finish
  let body := if twice then Path.step (.load loc 0) write else write
  .probe (d := .destination) ⟨1, fun {n} _ args => .full (probeWord n args[0]) 1⟩
    (.step (.load loc 1) body) Guard.finish

def runGuard (twice : Bool) (b : Buffer) (args : Vector Word 2) : Receipt :=
  let out := Guard.eval (guard twice) b args
  let after : Buffer := ⟨out.state.data.toArray, b.capacity, by simpa using b.fits⟩
  let work := 0 + (out.work + 2)
  ⟨.ok (.word out.state.vars[1]), after, 0, work, price twice - work⟩

theorem guard_receipt (twice : Bool) (b : Buffer) (args : Vector Word 2) :
    runGuard twice b args = expected twice b args := by
  cases twice <;> by_cases h : args[0].val < b.data.size <;>
    simp [runGuard, guard, expected, price, Guard.eval, Scan.onDestination, Scan.once,
      Guard.finish, probeWord, h,
      Scope.extend, Path.step, Path.probe, Path.charge, Action.load, Action.store,
      Timed.full, Timed.bind, Timed.map, Timed.add, Buffer.write]
  all_goals repeat' first | apply And.intro | rfl
  · change (args.set 1 b.data[args[0].val] (by decide))[1] = _
    rw [Vector.getElem_set_self]
  · let old := b.data[args[0].val]
    change ((args.set 1 old (by decide)).set 0 old (by decide))[1] = _
    simp [old]

/-- Check the actual compiler and executor, including the entire buffer and
    unused credits. Only the original program needs steps infer. -/
theorem compiled_receipt (twice : Bool) (b : Buffer) (args : Vector Word 2) (space : Nat) :
    (compile (decl twice (if twice then none else some (.lit 11)))).map (fun p =>
      let out := p.run b args space
      (⟨out.result, out.after, out.scratch, out.work, out.refund⟩ : Receipt)) =
        .ok (expected twice b args) := by
  rw [← guard_receipt]
  cases twice <;> rfl

/-- All data access remains on the successful edge. Bit 32 identifies the
    hit, even when the old value equals the fallback. -/
def emit (twice : Bool) : String :=
  (if twice then "" else "; ModuleID = '<stdin>'\n") ++
  "source_filename = \"v\"\n\n" ++
  "define i64 @kernel(ptr %data, i64 %len, i32 %x, i32 %fallback) {\n" ++
  "  %index = zext i32 %x to i64\n" ++
  "  %valid = icmp ult i64 %index, %len\n" ++
  "  br i1 %valid, label %hit, label %miss\n\n" ++
  "hit:                                              ; preds = %0\n" ++
  "  %slot = getelementptr i32, ptr %data, i64 %index\n" ++
  "  %old = load i32, ptr %slot, align 4\n" ++
  (if twice then "  %again = load i32, ptr %slot, align 4\n  %sum = add i32 %old, %again\n"
   else "  %sum = add i32 %old, %old\n") ++
  "  store i32 %sum, ptr %slot, align 4\n" ++
  "  %low = zext i32 %old to i64\n" ++
  "  %result = or i64 %low, 4294967296\n" ++
  "  ret i64 %result\n\n" ++
  "miss:                                             ; preds = %0\n" ++
  "  %other = zext i32 %fallback to i64\n" ++
  "  ret i64 %other\n}\n"

def replacement (cap : Nat) : String :=
  s!"fn doubleAt(mut array data, word x, word fallback) returns word steps at_most {cap} " ++
  "{\n  if index position = x in data {\n    load data[position] into fallback;\n" ++
  "    store data[position] fallback + fallback;\n  } else {\n  }\n  return fallback;\n}\n"

/-- Match both the input and the parsed output against the declarations
    in the receipt theorem. Ignore only parser source positions. -/
def check : (twice : Bool) → (f : ArrayFn) →
    Except String (PLift ({ f with source := {} } = decl twice f.budget))
  | true, ⟨"doubleAt", "data", ["x", "fallback"], _,
      [.atIndex "position" "data" (.var "x")
        (.step (.load "data" (.var "position") "fallback")
          (.step (.load "data" (.var "position") "x")
            (.step (.store "data" (.var "position") (.bin .add (.var "fallback") (.var "x"))) .done))) .done,
       .ret (some (.var "fallback"))], true, [], [], none, false, _⟩ => .ok ⟨rfl⟩
  | false, ⟨"doubleAt", "data", ["x", "fallback"], _,
      [.atIndex "position" "data" (.var "x")
        (.step (.load "data" (.var "position") "fallback")
          (.step (.store "data" (.var "position") (.bin .add (.var "fallback") (.var "fallback"))) .done)) .done,
       .ret (some (.var "fallback"))], true, [], [], none, false, _⟩ => .ok ⟨rfl⟩
  | _, _ => .error "unexpected checked update"

def parse (twice : Bool) (text : String) : Except String ArrayFn := do
  let ⟨[], none, [], [], [f], []⟩ ← parseModuleSource text
    | throw "expected a single function without imports or exports"
  let _ ← check twice f
  return f

def run (path : String) (out : System.FilePath) (candidate : Option String) : IO Unit := do
  let f ← IO.ofExcept (parse true (← IO.FS.readFile path))
  let some (.lit cap) := f.budget | throw (IO.userError "expected a constant budget")
  let _ ← IO.ofExcept (compile { f with budget := none })
  IO.FS.createDir out
  IO.FS.writeFile (out / "source.ll") (emit true)
  let ir ← match candidate with
    | some file => IO.FS.readFile file
    | none => do
      let result ← IO.Process.output { cmd := "opt-21", args := #["-S", "-passes=early-cse", "-"] } (emit true)
      unless result.exitCode == 0 do throw (IO.userError result.stderr)
      pure result.stdout
  unless ir == emit false do throw (IO.userError "expected canonical single-load LLVM module")
  let lib := replacement cap
  let target ← IO.ofExcept (parse false lib)
  let some (.lit promised) := target.budget | throw (IO.userError "missing replacement budget")
  unless promised == cap do throw (IO.userError "changed budget")
  let _ ← IO.ofExcept (compile target)
  unless cap == 11 do throw (IO.userError "receipt requires an 11-step promise")
  IO.FS.writeFile (out / "optimized.ll") ir
  IO.FS.writeFile (out / "optimized.vlib") lib
  IO.println "doubleAt: 2 loads -> 1, hit 13 -> 11 V steps, miss 4 -> 4"

end Memory

def main (args : List String) : IO Unit := do
  match args with
  | [src, out] => Memory.run src out none
  | [src, out, ir] => Memory.run src out (some ir)
  | _ => throw (IO.userError "expected SOURCE.vlib NEW_DIRECTORY [CANDIDATE.ll]")
