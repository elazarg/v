import V.Parser
import V.ArrayChecker

namespace Alias
open V V.Borrow V.Borrow.Indexed

def decl (fixed reload : Bool) (budget : Option Cost) : ArrayFn :=
  let delta := if fixed then Expr.lit 1 else .var "delta"
  let load := IndexStmt.load "data" (.var "sourceIndex") "fallback"
  let store := IndexStmt.store "data" (.var "targetIndex") (.bin .add (.var "fallback") (.lit 1))
  let hit : CheckedBlock := .step load (.step store (if reload then .step load .done else .done))
  { name := "copyNext", array := "data", params := ["x", "delta", "fallback"],
    returnsWord := true, budget,
    body := [.atIndex "sourceIndex" "data" (.var "x")
      (.probe "targetIndex" (.bin .add (.var "x") delta, "data") hit .done .done) .done,
      .ret (some (.var "fallback"))] }

def one : Word := ⟨1, by decide⟩
def add (x d : Word) := Bin.add.evalWord x d

theorem separated (x : Word) : (add x one).val ≠ x.val := by
  change (x.val + 1) % 4294967296 ≠ x.val
  omega

def offset (fixed : Bool) (args : Vector Word 3) :=
  add args[0] (if fixed then one else args[1])

def guard (fixed reload : Bool) : Indexed.Guard 3 :=
  let outer : Indexed.Location (Scope bounded [.destination, .destination]) := ⟨1, fun ctx => ctx.bindings 1⟩
  let inner : Indexed.Location (Scope bounded [.destination, .destination]) := ⟨1, fun ctx => ctx.bindings 0⟩
  let load := Action.load (k := 3) outer 2
  let store := Action.store (k := 3) inner (fun v => .full (add v[2] one) 3)
  let finish : Path bounded 3 [.destination, .destination] Cost := Guard.finish.weaken.weaken
  let hit := Path.step load (.step store (if reload then .step load finish else finish))
  .probe (d := .destination) ⟨1, fun {n} _ v => .full (probeWord n v[0]) 1⟩
    (.probe (d := .destination) ⟨3, fun {n} _ v => .full (probeWord n (offset fixed v)) 3⟩ hit Guard.finish.weaken) Guard.finish

structure Receipt where
  result : Completion true
  after : Buffer
  scratch : Nat
  work : Nat
  refund : Nat

def price (reload : Bool) := if reload then 17 else 15

def expected (fixed reload : Bool) (b : Buffer) (v : Vector Word 3) : Receipt :=
  let i := v[0].val
  let j := (offset fixed v).val
  if hi : i < b.data.size then
    if hj : j < b.data.size then
      let old := b.data[i]
      let result := if reload ∧ j = i then add old one else old
      ⟨.ok (.word result), b.write j (add old one) hj, 0, price reload, 0⟩
    else ⟨.ok (.word v[2]), b, 0, 8, price reload - 8⟩
  else ⟨.ok (.word v[2]), b, 0, 4, price reload - 4⟩

def runGuard (fixed reload : Bool) (b : Buffer) (v : Vector Word 3) : Receipt :=
  let out := Guard.eval (guard fixed reload) b v
  let after : Buffer := ⟨out.state.data.toArray, b.capacity, by simpa using b.fits⟩
  let work := 0 + (out.work + 2)
  ⟨.ok (.word out.state.vars[2]), after, 0, work, price reload - work⟩

theorem guard_receipt (fixed reload : Bool) (b : Buffer) (v : Vector Word 3) :
    runGuard fixed reload b v = expected fixed reload b v := by
  cases reload <;> by_cases hi : v[0].val < b.data.size <;>
    by_cases hj : (offset fixed v).val < b.data.size <;>
    simp [runGuard, guard, expected, price, Guard.eval, Scan.onDestination, Scan.once,
      Guard.finish, probeWord, hi, hj, Timed.full, Timed.map, Timed.bind, Timed.add,
      Scope.extend, Path.weaken, Path.step, Path.probe, Path.charge,
      Action.load, Action.store, Buffer.write]
  all_goals repeat' first | apply And.intro | rfl
  all_goals
    change (Vector.set _ 2 _ (by decide) : Vector Word 3)[2] = _
    rw [Vector.getElem_set_self]
  · rfl
  change (b.data.toVector.set (offset fixed v).val (add b.data[v[0].val] one) hj)[v[0].val] = _
  rw [Vector.getElem_set]
  rfl

theorem compiled_receipt (fixed reload : Bool) (b : Buffer) (v : Vector Word 3) (space : Nat) :
    (compile (decl fixed reload (if reload then none else some (.lit 15)))).map (fun p =>
      let out := p.run b v space
      (⟨out.result, out.after, out.scratch, out.work, out.refund⟩ : Receipt)) =
        .ok (expected fixed reload b v) := by
  rw [← guard_receipt]
  cases fixed <;> cases reload <;> rfl

def Safe (fixed : Bool) : Prop :=
  ∀ (b : Buffer) (v : Vector Word 3),
    (expected fixed true b v).result = (expected fixed false b v).result ∧
    (expected fixed true b v).after = (expected fixed false b v).after

theorem safe_iff (fixed : Bool) : Safe fixed ↔ fixed = true := by
  cases fixed
  · constructor
    · intro h
      have bad := (h ⟨#[one], 1, by decide⟩ #v[⟨0, by decide⟩, ⟨0, by decide⟩, one]).1
      change Completion.ok (.word (add one one)) = .ok (.word one) at bad
      cases bad
    · simp
  · refine ⟨fun _ => rfl, fun _ b v => ?_⟩
    simp only [expected, offset, ite_true]
    split
    · split <;> simp [separated]
    · simp

/-- Recognize the four V fixtures used in the replay, including the deliberately
    unsound one. Parsing and recognition do not themselves establish safety. -/
def check : (f : ArrayFn) → Except String
    ((fixed : Bool) × (reload : Bool) × PLift ({ f with source := {} } = decl fixed reload (some (.lit 15))))
  | ⟨"copyNext", "data", ["x", "delta", "fallback"], some (.lit 15),
      [.atIndex "sourceIndex" "data" (.var "x")
        (.probe "targetIndex" (.bin .add (.var "x") delta, "data")
          (.step (.load "data" (.var "sourceIndex") "fallback")
            (.step (.store "data" (.var "targetIndex") (.bin .add (.var "fallback") (.lit 1))) rest))
          .done .done) .done, .ret (some (.var "fallback"))], true, [], [], none, false, _⟩ =>
    match delta, rest with
    | .lit 1, .done => .ok ⟨true, false, ⟨rfl⟩⟩
    | .lit 1, .step (.load "data" (.var "sourceIndex") "fallback") .done => .ok ⟨true, true, ⟨rfl⟩⟩
    | .var "delta", .done => .ok ⟨false, false, ⟨rfl⟩⟩
    | .var "delta", .step (.load "data" (.var "sourceIndex") "fallback") .done => .ok ⟨false, true, ⟨rfl⟩⟩
    | _, _ => .error "unexpected offset or reload"
  | _ => .error "unexpected checked copy"

def parse (path : String) : IO (Bool × Bool) := do
  let ⟨[], none, [], [], [f], []⟩ ← IO.ofExcept (parseModuleSource (← IO.FS.readFile path))
    | throw (IO.userError "expected one declaration")
  let ⟨fixed, reload, _⟩ ← IO.ofExcept (check f)
  let _ ← IO.ofExcept (compile (if reload then { f with budget := none } else f))
  return (fixed, reload)

def validate (fixed : Bool) : Except String (PLift (Safe fixed)) :=
  if h : fixed = true then .ok ⟨(safe_iff fixed).mpr h⟩
  else .error "alias counterexample at x = delta = 0"

end Alias

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw (IO.userError "expected SOURCE.vlib CANDIDATE.vlib")
  let (fixed, true) ← Alias.parse src | throw (IO.userError "expected a reload")
  let (other, false) ← Alias.parse dst | throw (IO.userError "expected reuse")
  unless fixed == other do throw (IO.userError "changed offset")
  let _ ← IO.ofExcept (Alias.validate fixed)
  IO.println "copyNext: reuse across a distinct write saves two V steps on hits"
