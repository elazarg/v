import V.Local
import V.ArrayControl
import V.LinearBind

namespace V.Borrow

/-- Private words extend the frame in declaration order. Initializers
    close over only earlier slots. A call always prepares a fresh frame. -/
structure Init (k : Nat) where
  names : List String
  frame : Frame k names.length

private structure Input (env : Init k) where
  cost : Nat
  timed : Vector Word env.names.length → Timed Word cost
  upper : Linear.Operand k
  valid : ∀ args, (timed (env.frame.run args)).val.val ≤ (upper.read args).val

private def Init.push (env : Init k) (name : String) (input : Input env) : Init k where
  names := env.names ++ [name]
  frame := {
    cost := env.frame.cost + input.cost + 1
    timed args :=
      ((env.frame.timed args).bind fun words =>
        (input.timed words).map fun w => Vector.cast (by simp) (words.push w)).add 1
    bounds := Vector.cast (by simp) (env.frame.bounds.push input.upper)
    valid args i := by
      simp only [Timed.add, Timed.bind, Timed.map, Vector.getElem_map, Vector.getElem_cast, Vector.getElem_push]
      split
      · rename_i hi
        simpa only [Vector.getElem_map] using env.frame.valid args ⟨i.val, hi⟩
      · exact input.valid args }

private def Init.entry (names : List String) : Init names.length :=
  ⟨names, ⟨0, fun args => .full args 0, Vector.ofFn Linear.Operand.param,
    fun args i => by simp [Linear.Operand.read, Timed.full]⟩⟩

/-- Locals and call arguments use the same substitution. Copies keep
    their original bound. Arbitrary arithmetic may wrap to any word. -/
private def Init.input (env : Init k) (expr : Expr) :
    Except String (Input env) := do
  match expr with
  | .var x =>
    let i ← wordSlot env.names x
    return ⟨1, fun words => .full words[i.val] 1, env.frame.bounds[i.val], fun args => by
      simpa only [Vector.getElem_map, Timed.full, Frame.run] using env.frame.valid args i⟩
  | .lit n =>
    let w ← wordLiteral n
    return ⟨1, fun _ => .full w 1, .lit w, fun _ => Nat.le_refl _⟩
  | _ =>
    let run ← timedFormula (frameWord env.names) expr
    return ⟨expr.cost, run, Linear.Code.wordLimit, fun args => Linear.Code.withinLimit _ args⟩

def prepareWords (params : List String) (locals : List (String × Expr))
    (reserved : List String := []) : Except String (Init params.length) := do
  let mut env := Init.entry params
  for (name, expr) in locals do
    let root := wordRoot name
    if (reserved ++ params).contains root || env.names.contains name then
      throw s!"local '{name}' shadows an existing binding"
    let input ← env.input expr
    env := env.push name input
  return env

def prepareLocals (f : ArrayFn) : Except String (Init f.params.length) := do
  unless (f.array :: f.inputs ++ f.params).Nodup do
    throw "array and word parameter names must be distinct"
  prepareWords f.params f.locals (f.array :: f.inputs)

private theorem sum_paid (xs : List α) (price : α → Nat) (run : ∀ x, Timed Word (price x)) :
    (xs.map fun x => (run x).spent).sum ≤ (xs.map price).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x _ ih => exact Nat.add_le_add (run x).paid ih

/-- Evaluate all arguments in the caller before installing the new frame. -/
def prepareCall (f g : ArrayFn) (args : List Expr) :
    Except String (Frame f.params.length g.params.length) := do
  let entry := Init.entry f.params
  let values ← args.mapM entry.input
  if h : values.length = g.params.length then
    let inputs : Vector _ g.params.length := ⟨values.toArray, by simpa using h⟩
    return {
      cost := (values.map Input.cost).sum
      timed args :=
        -- Keep the argument list in source order until the final frame.
        -- List.map reduces even when the input words are symbolic.
        let results := values.map fun v =>
          let r := v.timed args
          (r.val, r.spent)
        ⟨⟨(results.map Prod.fst).toArray, by simp [results, h]⟩,
          (results.map Prod.snd).sum, by
            simpa only [results, List.map_map, Function.comp_def] using
              sum_paid values Input.cost (fun v => v.timed args)⟩
      bounds := inputs.map (·.upper)
      valid := fun args i => by
        simpa [inputs, Vector.getElem_map] using! inputs[i.val].valid args }
  else throw s!"'{g.name}' expects {g.params.length} word arguments, got {args.length}"

end V.Borrow
