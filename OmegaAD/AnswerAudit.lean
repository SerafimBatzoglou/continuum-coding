import OmegaAD.Answer
import Lean.Util.CollectAxioms

-- Adapted from the Paper II declaration audit. Final proof audit.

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

#print OmegaAD.Spec.Cond
#print OmegaAD.Spec.Promise
#print OmegaAD.Spec.Local.Parameter
#print OmegaAD.Spec.Local.Pass
#print OmegaAD.Spec.Model.Generic
#print OmegaAD.Spec.Model.system
#print OmegaAD.Spec.Simple
#print OmegaAD.Spec.Core
#print OmegaAD.Spec.Core.Reads
#print OmegaAD.Spec.Model
#print OmegaAD.Spec.Tower.Chain
#print OmegaAD.Spec.Towers
#print OmegaAD.Spec.Model.PIC
#print OmegaAD.Spec.Verified
#print OmegaAD.Spec.Decision
#print OmegaAD.Spec.Ticket
#print OmegaAD.Spec.specialist
#print OmegaAD.Spec.decide_stage
#print axioms OmegaAD.Spec.reaches
#print axioms OmegaAD.Spec.adjoin
#print axioms OmegaAD.Spec.specializes
#print axioms OmegaAD.Spec.size
#print axioms OmegaAD.Spec.Sample.disperse
#print axioms OmegaAD.Spec.Request.barrier
#print axioms OmegaAD.Spec.Core.meeting
#print axioms OmegaAD.Spec.Model.proper
#print axioms OmegaAD.Spec.points
#print axioms OmegaAD.Spec.preserves
#print axioms OmegaAD.Spec.joint_order
#print axioms OmegaAD.Spec.survives
#print axioms OmegaAD.Spec.Model.isomorphism
#print axioms OmegaAD.Spec.Tower.result
#print axioms OmegaAD.Spec.Model.intersect
#print axioms OmegaAD.Spec.Model.bound_all
#print axioms OmegaAD.Spec.simple
#print axioms OmegaAD.Spec.local_step
#print axioms OmegaAD.Spec.specialist
#print axioms OmegaAD.Spec.read_tree
#print axioms OmegaAD.Spec.decide_stage
#print CS.mixed
#print CS.Exact
#print axioms CS.mixed_order
#print axioms CS.Presents.exact
#print CS.Preservation
#print CS.Printed
#print CS.UniversalTest
#print CS.StageTest
#print CS.Display
#print CS.Iterates
#print CS.Written
#print CS.Output
#print CS.Result
#print Space.Topology
#print Space.EmbeddingValue
#print OmegaAD.Projection.compile
#print OmegaAD.Projection.Projects
#print Further
#print RefinedModel
#print LiteralDefinition
#print PreparationSteps
#print OmegaAD.answer
#print axioms CS.coverList
#print axioms CS.Reading.quotient
#print axioms CS.applicable
#print axioms CS.Applicable.inner
#print axioms CS.test
#print axioms CS.proper_quiet
#print axioms CS.Sound.preserves
#print axioms CS.scheduled
#print axioms CS.prime
#print axioms CS.run
#print axioms CS.exact_size
#print axioms CS.coding
#print axioms Space.member
#print axioms Space.topology
#print axioms OmegaAD.Projection.V.eval
#print axioms OmegaAD.Projection.BV.eval
#print axioms OmegaAD.Projection.BV.range_eq
#print axioms OmegaAD.Projection.BV.size
#print axioms OmegaAD.Projection.projects
#print axioms OmegaAD.further
#print axioms OmegaAD.refinement
#print axioms OmegaAD.answer
