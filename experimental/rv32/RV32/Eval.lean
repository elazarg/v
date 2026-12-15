import RV32.IR
import V.Scan

namespace RV32
open V

private def requireSome (x : Option α) (msg : String) : Except String α :=
  match x with | some a => .ok a | none => .error msg

private def get (xs : Array α) (i : Nat) : Except String α :=
  requireSome xs[i]? s!"IR index {i} outside {xs.size} entries"

private def put (xs : Array Word) (i : Nat) (w : Word) : Except String (Array Word) :=
  if h : i < xs.size then .ok (xs.set i w h) else .error "invalid IR write"

private abbrev PureCall := Nat → Array Word → Except String Word

private partial def eval (call : PureCall) (read : Place → Except String Word) : Term → Except String Word
  | .lit x => .ok x
  | .read p => read p
  | .bin op x y => return op.evalWord (← eval call read x) (← eval call read y)
  | .cmp op x y => return op.evalWord (← eval call read x) (← eval call read y)
  | .min x y => return min (← eval call read x) (← eval call read y)
  | .choose p x y => return Word.select (← eval call read p) (← eval call read x) (← eval call read y)
  | .call i xs => do call i (← xs.mapM (eval call read)).toArray

private structure Frame where
  vars : Array Word
  data : Array Word
  result : Option Word := none
  deriving Inhabited

private def Frame.read (f : Frame) (indices : Array Nat) : Place → Except String Word
  | .slot i => get f.vars i
  | .element depth => do get f.data (← get indices depth)

private def Frame.write (f : Frame) (indices : Array Nat) (dest : Place) (v : Word) :
    Except String Frame := do
  match dest with
  | .slot i => return { f with vars := ← put f.vars i v }
  | .element depth => return { f with data := ← put f.data (← get indices depth) v }

private def halted : Except String Frame → Bool
  | .ok f => f.result.isSome
  | .error _ => true

private partial def run (call : PureCall) (indices : Array Nat) (start : Frame)
    (body : List Stmt) : Except String Frame := do
  let mut f := start
  for op in body do
    let read := eval call (f.read indices)
    match op with
    | .assign dest t => f ← f.write indices dest (← read t)
    | .branch test yes no => f ← run call indices f (if (← read test).val != 0 then yes else no)
    | .probe t yes no =>
      let j := (← read t).val
      f ← if j < f.data.size then run call (indices.push j) f yes else run call indices f no
    | .scan reverse extent body =>
      let n := f.data.size
      let limit ← match extent with
        | .all => pure n
        | .divided d => pure (n / d)
        | .limit e => do pure (← read e).val
      let visit := fun (x : Except String Frame) (i : Fin n) =>
        x.bind fun frame => run call (indices.push i.val) frame body
      f ← Scan.run reverse halted visit (.ok f) limit
    | .mac item factor carry =>
      let value := f.read indices
      let (lo, hi) := Word.mac (← value item) (← value factor) (← value carry)
      f ← (← f.write indices item lo).write indices carry hi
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

private def readParam (vars : Array Word) : Place → Except String Word
  | .slot i => get vars i
  | .element _ => .error "no active loan"

private def route (m : Image) (x : Snapshot) (vars : Array Word) : Route →
    Except String (Tag × Snapshot)
  | .exit t => .ok (t, x)
  | .branch p y n => do
    if (← eval (pureCall m) (readParam vars) p).val != 0 then route m x vars y else route m x vars n
  | .bind t next => do route m x (vars.push (← eval (pureCall m) (readParam vars) t)) next
  | .lend side i ts bindResult next => do
    let args ← ts.mapM (eval (pureCall m) (readParam vars))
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
