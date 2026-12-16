import V.ArrayChecker
import V.WordLink

namespace V

/-- Called only after the word pass has already failed. Resolve later
    declarations against successful definitions and discard every table.
    Unavailable imports and transitive clients cannot cause cascades. -/
def independentErrors (types : List LinearType) (arrays : List ArrayFn) (owners : List OwnFn)
    (env : WordEnv) : List String := Id.run do
  let mut known : Std.HashSet String := {}
  let mut found := []
  for f in arrays do
    if f.calls.all known.contains then
      if let .ok bound := env.bindArray f then
        known := known.insert f.name
        found := bound :: found
  let owners := Borrow.independentOwners (owners.filterMap fun f => (env.bindOwner f).toOption)
    known.contains
  let p : Pool := {
    steps := 0, cells := 0, slots := 0, frames := 0, body := [], types,
    functions := found.reverse, owners, wordPrices := env.prices }
  match Borrow.link p with
  | .error msg => return [msg]
  | .ok _ => return []

end V
