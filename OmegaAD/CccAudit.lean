import OmegaAD.Ccc
import Lean.Util.CollectAxioms

-- Adapted from the Paper II declaration audit. Direct ccc coding endpoint.

/-! Inspect every declaration in the project modules in the final import,
including definitions that do not contribute to a named endpoint. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`Continuum, `Flypitch4, `Moore, `Neutral, `PaperII, `OmegaAD,
        `CardinalProof, `ClubProof, `CollapseProofInduction, `CollapseProof].any (·.isPrefixOf mod) then
      modules := modules + 1
      logInfo m!"SOURCE {mod}"
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{name} in {mod} depends on {ax}"
  if count == 0 then throwError "Empty audit"
  logInfo m!"Audited {count} declarations in {modules} modules."

open OmegaAD OmegaAD.Logic OmegaAD.Forcing OmegaAD.Tree
#print PiOne
#print PiOne.holds
#print OmegaAD.inV
#print OmegaAD.boolean_any
#print Paints
#print Protected
#print Roots.Finds
#print Primal
#print Copy
#print Conclusions
#print OmegaAD.Tree.ccc_conclusion
#print axioms OmegaAD.inV
#print axioms OmegaAD.boolean_any
#print axioms OmegaAD.identified
#print axioms certificate
#print axioms Protected.survive
#print axioms Diagram.tag_iff
#print axioms compare_support
#print axioms frame
#print axioms rigid
#print axioms OmegaAD.Tree.conclusion
#print axioms OmegaAD.Tree.ccc_conclusion
#print Tail.Seed
#print Tail.Free
#print Tail.Colored
#print Tail.AS22
#print AS61
#print Roots.AllBranch
#print FS.Planned
#print FS.Valid
#print FS.Output
#print Designated
#print Nonmax
#print Retained
#print FS.direct
#print axioms Tail.realize
#print axioms least
#print axioms OmegaAD.Selection.spec_ccc
#print axioms FS.final_cc
#print axioms FS.scheduled
#print axioms FS.prime
#print axioms FS.lower
#print axioms OmegaAD.retained
#print axioms OmegaAD.nonmax
#print axioms FS.direct
#print Model.familySet
#print Model.almostDisjoint
#print Model.Semantics
#print Model.Both
#print Prepare.Adjusted
#print Prepare.Guessed
#print DirectModel
#print coding
#print ccc_endpoint
#print axioms Model.member
#print axioms Model.set_size
#print axioms Model.semantics
#print axioms Model.no_diamond
#print axioms Model.both
#print axioms Prepare.first
#print axioms Prepare.second
#print axioms Prepare.guess
#print axioms coding
#print axioms ccc_endpoint
