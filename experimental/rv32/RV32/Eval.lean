import RV32.IR

namespace RV32
open V

private def requireSome (x : Option α) (msg : String) : Except String α :=
  match x with | some a => .ok a | none => .error msg

private def get (xs : Array α) (i : Nat) : Except String α :=
  requireSome xs[i]? s!"IR index {i} outside {xs.size} entries"

private def put (xs : Array Word) (i : Nat) (w : Word) : Except String (Array Word) :=
  if h : i < xs.size then .ok (xs.set i w h) else .error "invalid IR write"

private abbrev PureCall := Nat → Array Word → Except String Word

private partial def eval (call : PureCall) (vars : Array Word) : Term → Except String Word
  | .lit x => .ok x
  | .slot i => get vars i
  | .bin op x y => return op.evalWord (← eval call vars x) (← eval call vars y)
  | .cmp op x y => return op.evalWord (← eval call vars x) (← eval call vars y)
  | .min x y => return min (← eval call vars x) (← eval call vars y)
  | .choose p x y => return Word.select (← eval call vars p) (← eval call vars x) (← eval call vars y)
  | .call i xs => do call i (← xs.mapM (eval call vars)).toArray

private structure Frame where
  vars : Array Word
  data : Array Word
  result : Option Word := none
  deriving Inhabited

private partial def run (call : PureCall) (indices : Array Nat) (start : Frame)
    (body : List Stmt) : Except String Frame := do
  let mut f := start
  for op in body do
    let read := eval call f.vars
    match op with
    | .assign i t => f := {f with vars := ← put f.vars i (← read t)}
    | .branch test yes no => f ← run call indices f (if (← read test).val != 0 then yes else no)
    | .probe depth t yes no =>
      unless indices.size == depth do throw "misplaced probe"
      let j := (← read t).val
      f ← if j < f.data.size then run call (indices.push j) f yes else run call indices f no
    | .load depth i => f := {f with vars := ← put f.vars i (← get f.data (← get indices depth))}
    | .store depth t => f := {f with data := ← put f.data (← get indices depth) (← read t)}
    | .ret t => return {f with result := some (← read t)}
    if f.result.isSome then return f
  return f

private def invoke (call : PureCall) (k : Kernel) (args data : Array Word) :
    Except String Frame := do
  unless args.size == k.arity do throw "wrong IR arity"
  let vars := args ++ Array.replicate (k.slots - k.arity) ⟨0, by decide⟩
  run call #[] {vars, data} k.body

private partial def pureCall (m : Image) (i : Nat) (args : Array Word) : Except String Word := do
  let out ← invoke (pureCall m) (← get m.words i) args #[]
  requireSome out.result "missing word result"

private def route (m : Image) (x : Snapshot) (vars : Array Word) : Route →
    Except String (Tag × Snapshot)
  | .exit t => .ok (t, x)
  | .branch p y n => do
    if (← eval (pureCall m) vars p).val != 0 then route m x vars y else route m x vars n
  | .bind t next => do route m x (vars.push (← eval (pureCall m) vars t)) next
  | .lend side i ts bindResult next => do
    let args ← ts.mapM (eval (pureCall m) vars)
    let f ← invoke (pureCall m) (← get m.edits i) args.toArray
      (if side == .state then x.state else x.output)
    let x := match side with
      | .state => {x with state := f.data}
      | .output => {x with output := f.data}
    let vars ← if bindResult then do
        pure (vars.push (← requireSome f.result "missing edit result"))
      else pure vars
    route m x vars next

def Image.step (m : Image) (x : Snapshot) (event : Word) : Except String (Tag × Snapshot) := do
  unless x.state.size == 4 && x.output.size == m.width && event.val ≤ 256 do
    throw "invalid controller input"
  route m x #[event] m.router

end RV32
