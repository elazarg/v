import V

namespace TestSuite
open V

def requireCheck (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError s!"test failed: {label}")

def expectError {α : Type} (label : String) (result : Except String α) : IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"expected error: {label}")

def expectErrorContaining {α : Type} (label detail : String)
    (result : Except String α) : IO Unit :=
  match result with
  | .error actual =>
    unless actual.contains detail do
      throw (IO.userError s!"{label}: expected error containing '{detail}', got '{actual}'")
  | .ok _ => throw (IO.userError s!"expected error: {label}")

def fromExcept {α : Type} (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

def poolSource (steps cells slots frames : Nat) (body : String) : String :=
  s!"pool steps {steps} cells {cells} slots {slots} frames {frames} " ++ "{" ++ body ++ "}"

def preparePool (source : String) : IO (List Entry × Pool) := do
  let (decls, pool) ← fromExcept (parsePool source)
  let entries ← fromExcept (check decls)
  return (entries, pool)

def expectPoolError (label source : String) : IO Unit := do
  let (entries, pool) ← preparePool source
  expectError label (Pool.check entries pool)

end TestSuite
