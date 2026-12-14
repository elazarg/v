import TestSuite.Support

namespace TestSuite.LinearTypes
open V V.Linear

def run : IO Unit := do
  let (_, decls, _, _, _) ← fromExcept (parseModule "
    linear Hidden { Wrap(array); }
    exits Exposed { Success(Hidden); Failure(array); }
  ")
  let env ← fromExcept (TypeEnv.build (decls.map fun d => { d with origin := "provider" }))
  for p in primitives do
    expectError s!"primitive {p.name} cannot be wrapped"
      (env.wrapTarget "provider" p.name)
  for (name, visible) in [("Hidden", false), ("Exposed", true)] do
    let port ← fromExcept (env.wrapTarget "provider" name)
    requireCheck "lookup returns the declared type" (port.name == name)
    requireCheck "public exits agree with client match access"
      (env.publicExits port == visible && (env.checkMatch "client" name).isOk == visible)
    let _ ← fromExcept (env.checkMatch "provider" name)
    expectErrorContaining "only the declaring module can wrap" "private"
      (env.wrapTarget "client" name)
  expectErrorContaining "no forward reference to the private payload" "unknown linear type"
    (TypeEnv.build decls.reverse)
  expectErrorContaining "duplicate nominal identity" "duplicate linear type"
    (TypeEnv.build (decls ++ decls))
  expectErrorContaining "a primitive name cannot be shadowed" "duplicate linear type"
    (TypeEnv.build [{ name := "reservation", cases := [("Fake", "array")] }])

end TestSuite.LinearTypes
