import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Main
import Proofs

/- Select by defining module so private proofs and declarations outside
   namespace V are included. Check definitions as well as theorems. -/
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let header := (← Lean.getEnv).header
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  for name in header.moduleNames, data in header.moduleData do
    if name == `Main || (`V).isPrefixOf name || (`Proofs).isPrefixOf name then
      modules := modules + 1
      for claim in data.constNames do
        checked := checked + 1
        for ax in ← Lean.collectAxioms claim do
          unless allowed.contains ax do
            throwError "{claim} in {name} depends on unexpected axiom {ax}"
  if checked == 0 then throwError "No V declarations audited"
  Lean.logInfo m!"Audited {checked} declarations in {modules} modules including Main"
