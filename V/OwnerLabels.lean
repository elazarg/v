import V.PoolSyntax

namespace V.OwnShape

/-- Name resolution uses only explicit products. The ownership checker
    separately validates the entire pattern against the current port. -/
def route (label : String) : OwnShape → Option (List Bool)
  | .name n => if n = label then some [] else none
  | .pair l r =>
    match route label l with
    | some steps => some (false :: steps)
    | none => (route label r).map (true :: ·)

def fieldPath (steps : List Bool) : String :=
  if steps.isEmpty then "self"
  else String.intercalate "." (steps.map fun right => if right then "second" else "first")

end V.OwnShape
