import TheoremA
import Lean.Util.CollectAxioms

/-! Inspect every declaration in the project modules in the final import,
including definitions that do not contribute to a named endpoint. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`Continuum, `Flypitch4, `VerificationPilot, `CardinalProof, `ClubProof,
        `CollapseProofInduction, `CollapseProof, `TheoremA].any (·.isPrefixOf mod) then
      modules := modules + 1
      logInfo m!"SOURCE {mod}"
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{name} in {mod} depends on {ax}"
  if count == 0 then throwError "Empty audit"
  logInfo m!"Audited {count} declarations in {modules} modules."

open Continuum Continuum.FiniteHeight
#check Values.CantorBernstein.result
#check Values.CollapseProof.result
#check Preparation.Batch.CardinalProof.result
#check StationaryName.ClubProof.result
#check TheoremA.verified
#check TheoremA.actualH
#check TheoremA.blockSizes
#check TheoremA.explicitModel
#check TheoremA.question53
#print axioms Values.CantorBernstein.result
#print axioms Values.CollapseProof.result
#print axioms Preparation.Batch.CardinalProof.result
#print axioms StationaryName.ClubProof.result
#print axioms TheoremA.verified
#print axioms TheoremA.actualH
#print axioms TheoremA.blockSizes
#print axioms TheoremA.explicitModel
#print axioms TheoremA.question53
