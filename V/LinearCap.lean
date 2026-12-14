import V.LinearUpper
import V.PoolSyntax

namespace V.Linear

def Operand.literal (n : Nat) : Except String Word :=
  match Word.ofNat? n with
  | some x => .ok x
  | none => .error s!"word literal {n} exceeds 4294967295"

def Operand.compile (params : List String) (a : OwnArg) :
    Except String (Operand params.length) := do
  match a with
  | .lit n =>
    let x ← literal n
    return .lit x
  | .var name =>
    let i := params.idxOf name
    if h : i < params.length then return .param ⟨i, h⟩
    else throw s!"unknown word '{name}'"

/-- Compile a resource cap using natural arithmetic and the declared word parameters.
    A reference to `capacity` is ambiguous if a word parameter has the same name. -/
def compileCap (names : List String) (expr : Expr) : Except String (Form names.length) :=
  match expr with
  | .lit n => .ok (.const n)
  | .var name =>
    let param := (List.finRange names.length).find? fun i => names[i] == name
    match name == "capacity", param with
    | true, none => .ok .capacity
    | true, some _ => .error "ambiguous resource cap variable 'capacity' also names a word parameter"
    | false, some i => .ok (.operand (.param i))
    | false, none => .error s!"unknown resource cap variable '{name}'"
  | .bin .add a b => return (← compileCap names a).add (← compileCap names b)
  | .bin .mul (.lit n) a | .bin .mul a (.lit n) => return (← compileCap names a).scale n
  | .bin .mul _ _ => .error "resource cap multiplication requires a literal factor"
  | .bin .sub _ _ => .error "resource caps do not support subtraction"
  | .bin .div _ _ => .error "resource caps do not support division"
  | .bin .mod _ _ => .error "resource caps do not support remainder"
  | .invoke .. => .error "resource caps do not support word calls"
  | .compare _ _ _ => .error "resource caps do not support comparisons"
  | .select _ _ _ => .error "resource caps do not support conditional expressions"
  | .length .. | .min .. => .error "resource caps do not support length or minimum"

/-- A time cap may multiply two affine factors. Keep the storage grammar
    affine so variable substitution can never raise the degree of time. -/
def compileTimeCap (label : String) (names : List String) : Expr → Except String (Time names.length)
  | .bin .add a b => return (← compileTimeCap label names a).add (← compileTimeCap label names b)
  | .bin .mul (.lit n) a | .bin .mul a (.lit n) => return (← compileTimeCap label names a).scale n
  | .bin .mul a b => do
    let factor := fun e => (compileCap names e).mapError fun msg =>
      s!"{label} products require two affine factors: {msg}"
    return Time.product (← factor a) (← factor b)
  | e => Time.ofForm <$> compileCap names e

end V.Linear
