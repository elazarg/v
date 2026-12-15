import V.Local
import V.ArrayControl
import V.LinearBind

namespace V.Borrow

/-- Private words extend the frame in declaration order. Initializers
    close over only earlier slots. A call always prepares a fresh frame. -/
structure Init (k : Nat) where
  names : List String
  frame : Frame k names.length
  timed : Vector Word k → Timed (Vector Word names.length) frame.cost

private def Init.push (env : Init k) (name : String) (v : Formula (Vector Word env.names.length))
    (timed : Vector Word env.names.length → Timed Word v.cost)
    (upper : Linear.Operand k)
    (ok : ∀ args, (v.read (env.frame.run args)).val ≤ (upper.read args).val) : Init k where
  names := env.names ++ [name]
  frame := {
    cost := env.frame.cost + v.cost + 1
    run args :=
      let words := env.frame.run args
      Vector.cast (by simp) (words.push (v.read words))
    bounds := Vector.cast (by simp) (env.frame.bounds.push upper)
    valid args i := by
      simp only [Vector.getElem_map, Vector.getElem_cast, Vector.getElem_push]
      split
      · rename_i hi
        simpa only [Vector.getElem_map] using env.frame.valid args ⟨i.val, hi⟩
      · exact ok args }
  timed args :=
    ((env.timed args).bind fun words =>
      (timed words).map fun w => Vector.cast (by simp) (words.push w)).add 1

private def Init.entry (names : List String) : Init names.length :=
  ⟨names, ⟨0, id, Vector.ofFn Linear.Operand.param, fun args i => by simp [Linear.Operand.read]⟩, fun args => .full args 0⟩

private structure Input (env : Init k) where
  value : Formula (Vector Word env.names.length)
  timed : Vector Word env.names.length → Timed Word value.cost
  upper : Linear.Operand k
  valid : ∀ args, (value.read (env.frame.run args)).val ≤ (upper.read args).val

/-- Locals and call arguments use the same substitution. Copies keep
    their original bound. Arbitrary arithmetic may wrap to any word. -/
private def Init.input (env : Init k) (expr : Expr) :
    Except String (Input env) := do
  match expr with
  | .var x =>
    let i ← wordSlot env.names x
    return ⟨⟨fun words => words[i.val], 1⟩, fun words => .full words[i.val] 1, env.frame.bounds[i.val], fun args => by
      simpa only [Vector.getElem_map] using env.frame.valid args i⟩
  | .lit n =>
    let w ← wordLiteral n
    return ⟨⟨fun _ => w, 1⟩, fun _ => .full w 1, .lit w, fun _ => Nat.le_refl _⟩
  | _ =>
    let run ← timedFormula (frameWord env.names) expr
    return ⟨⟨fun args => (run args).val, expr.cost⟩, run, Linear.Code.wordLimit, fun args => Linear.Code.withinLimit _ args⟩

def prepareWords (params : List String) (locals : List (String × Expr))
    (reserved : List String := []) : Except String (Init params.length) := do
  let mut env := Init.entry params
  for (name, expr) in locals do
    let root := (name.splitOn ".").headD name
    if (reserved ++ params).contains root || env.names.contains name then
      throw s!"local '{name}' shadows an existing binding"
    let input ← env.input expr
    env := env.push name input.value input.timed input.upper input.valid
  return env

def prepareLocals (f : ArrayFn) : Except String (Init f.params.length) := do
  unless (f.array :: f.inputs ++ f.params).Nodup do
    throw "array and word parameter names must be distinct"
  prepareWords f.params f.locals (f.array :: f.inputs)

/-- Evaluate all arguments in the caller before installing the new frame. -/
def prepareCall (f g : ArrayFn) (args : List Expr) :
    Except String (Frame f.params.length g.params.length) := do
  let entry := Init.entry f.params
  let values ← args.mapM entry.input
  if h : values.length = g.params.length then
    let inputs : Vector _ g.params.length := ⟨values.toArray, by simpa using h⟩
    return {
      cost := values.foldl (fun n v => n + v.value.cost) 0
      run := fun args => inputs.map fun v => v.value.read args
      bounds := inputs.map (·.upper)
      valid := fun args i => by
        simp only [Vector.getElem_map]
        exact inputs[i.val].valid args }
  else throw s!"'{g.name}' expects {g.params.length} word arguments, got {args.length}"

end V.Borrow
