import SingularRelease
import Lean.Util.CollectAxioms

/-! Inspect every declaration in the project modules in the final import,
including definitions that do not contribute to a named endpoint. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`Continuum, `Flypitch4, `ContinuumChoice].any (·.isPrefixOf mod) || mod.toString.startsWith "Singular" then
      modules := modules + 1
      logInfo m!"SOURCE {mod}"
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{name} in {mod} depends on {ax}"
  if count == 0 then throwError "Empty audit"
  logInfo m!"Audited {count} declarations in {modules} modules."

#check Singular.valid
#print axioms Singular.valid
#check Singular.identify
#print axioms Singular.identify
#check Singular.actualH
#print axioms Singular.actualH
#check Singular.plateau
#print axioms Singular.plateau
#check SingularProduct.bounded
#print axioms SingularProduct.bounded
#check SingularProduct.regular
#print axioms SingularProduct.regular
#check SingularProduct.forestRegular
#print axioms SingularProduct.forestRegular
#check SingularProduct.protect
#print axioms SingularProduct.protect
#check SingularProduct.forbidCone
#print axioms SingularProduct.forbidCone
#check SingularProduct.checked
#print axioms SingularProduct.checked
#check SingularHull.descent
#print axioms SingularHull.descent
#check SingularHull.impossible
#print axioms SingularHull.impossible
#check SingularProduct.spread
#print axioms SingularProduct.spread
#check SingularProduct.makeForest
#print axioms SingularProduct.makeForest
#check SingularProduct.fromFree
#print axioms SingularProduct.fromFree
#check SingularProduct.least
#print axioms SingularProduct.least
#check SingularProduct.invariant
#print axioms SingularProduct.invariant
#check SingularProduct.chosenOnly
#print axioms SingularProduct.chosenOnly
#check SingularProduct.exactNode
#print axioms SingularProduct.exactNode
#check SingularProduct.realization
#print axioms SingularProduct.realization
#print SingularProduct.FreeInput
#print SingularProduct.Exact
#print SingularProduct.Internal
#check Singular.Code.meaning
#print axioms Singular.Code.meaning
#check SingularProduct.disagree
#print axioms SingularProduct.disagree
#check SingularProduct.fresh
#print axioms SingularProduct.fresh
#check SingularProduct.addressExists
#print axioms SingularProduct.addressExists
#check SingularProduct.exactField
#print axioms SingularProduct.exactField
#check SingularProduct.uniqueRecord
#print axioms SingularProduct.uniqueRecord
#check SingularProduct.application
#print axioms SingularProduct.application
#print SingularProduct.Pattern
#print Singular.Code.Demands
#print Singular.Code.AtRank

#check SingularProduct.visibleValues
#print axioms SingularProduct.visibleValues
#check SingularProduct.decisions
#print axioms SingularProduct.decisions
#check SingularProduct.visibleRegular
#print axioms SingularProduct.visibleRegular
#check SingularProduct.finiteRegular
#print axioms SingularProduct.finiteRegular
#check SingularProduct.visibleSize
#print axioms SingularProduct.visibleSize
#check SingularProduct.allRegular
#print axioms SingularProduct.allRegular
#check SingularProduct.decisionPattern
#print axioms SingularProduct.decisionPattern
#check SingularProduct.forForest
#print axioms SingularProduct.forForest
#check SingularProduct.forcing
#print axioms SingularProduct.forcing
#print SingularProduct.Properties
#print SingularProduct.DecisionPattern
#print SingularProduct.RegularIn
#print SingularProduct.Visible
#print SingularProduct.Arithmetic

#check SingularProduct.rawInjective
#print axioms SingularProduct.rawInjective
#check SingularProduct.canonicalRank
#print axioms SingularProduct.canonicalRank
#check SingularProduct.entryAt
#print axioms SingularProduct.entryAt
#check SingularProduct.zeroVal
#print axioms SingularProduct.zeroVal
#check SingularProduct.storedGen
#print axioms SingularProduct.storedGen
#check SingularProduct.recoverNode
#print axioms SingularProduct.recoverNode
#check SingularProduct.storedLeast
#print axioms SingularProduct.storedLeast
#print SingularProduct.raw
#print SingularProduct.stored

#check Singular.Godel.evalOp
#print axioms Singular.Godel.evalOp
#check Singular.Godel.criteria
#print axioms Singular.Godel.criteria
#check Singular.Godel.hasPredicate
#print axioms Singular.Godel.hasPredicate
#check Singular.Godel.traceEval
#print axioms Singular.Godel.traceEval
#check Singular.Godel.stageUnique
#print axioms Singular.Godel.stageUnique
#check Singular.Godel.traceExists
#print axioms Singular.Godel.traceExists
#check Singular.Godel.certificate
#print axioms Singular.Godel.certificate
#check Singular.Godel.smallWitness
#print axioms Singular.Godel.smallWitness
#check Singular.Godel.condensation
#print axioms Singular.Godel.condensation
#check Singular.Godel.atSingular
#print axioms Singular.Godel.atSingular
#check Singular.Godel.smallLevel
#print axioms Singular.Godel.smallLevel
#check Singular.Godel.count
#print axioms Singular.Godel.count
#check Singular.Godel.actual
#print axioms Singular.Godel.actual
#check Singular.Godel.plateau
#print axioms Singular.Godel.plateau
#check Singular.Godel.smallTrace
#print axioms Singular.Godel.smallTrace
#check Singular.Godel.smallStage
#print axioms Singular.Godel.smallStage
#check Singular.Godel.site_eq
#print axioms Singular.Godel.site_eq
#check Singular.Godel.siteSmall
#print axioms Singular.Godel.siteSmall
#check SingularProduct.keepsCard
#print axioms SingularProduct.keepsCard
#check SingularProduct.keepsCof
#print axioms SingularProduct.keepsCof
#check SingularProduct.exactModel
#print axioms SingularProduct.exactModel
#check SingularProduct.forestModel
#print axioms SingularProduct.forestModel
#print Singular.Godel.Meaning
#print Singular.Godel.ClassOf
#print SingularProduct.Model
#print SingularProduct.KeepsCof
#print SingularProduct.ExactPreservation
#check Singular.Read.works
#print axioms Singular.Read.works
#check Singular.Read.checking
#print axioms Singular.Read.checking
#check Singular.Read.record_iff
#print axioms Singular.Read.record_iff
#check Singular.Read.decode
#print axioms Singular.Read.decode
#check Singular.Read.realized
#print axioms Singular.Read.realized
#check Singular.Write.tableLaw
#print axioms Singular.Write.tableLaw
#check Singular.Write.extract
#print axioms Singular.Write.extract
#check Singular.Write.sideForced
#print axioms Singular.Write.sideForced
#check Singular.Write.nodeForced
#print axioms Singular.Write.nodeForced
#check Singular.Write.unique
#print axioms Singular.Write.unique
#check Singular.BoolSet.bounded
#print axioms Singular.BoolSet.bounded
#check Singular.BoolSet.packed
#print axioms Singular.BoolSet.packed
#check Singular.BoolSet.nameOrd
#print axioms Singular.BoolSet.nameOrd
#check Singular.BoolSet.domainEq
#print axioms Singular.BoolSet.domainEq
#check Singular.BoolSet.normalize
#print axioms Singular.BoolSet.normalize
#check Singular.BoolSet.validValue
#print axioms Singular.BoolSet.validValue
#check Singular.BoolSet.lawAt
#print axioms Singular.BoolSet.lawAt
#check Singular.BoolSet.recordPacked
#print axioms Singular.BoolSet.recordPacked
#check Singular.BoolSet.literal
#print axioms Singular.BoolSet.literal
#check Singular.BoolSet.compareAt
#print axioms Singular.BoolSet.compareAt
#check Singular.BoolSet.mark
#print axioms Singular.BoolSet.mark
#check Singular.BoolSet.jointAt
#print axioms Singular.BoolSet.jointAt
#check Singular.Shared.pack
#print axioms Singular.Shared.pack
#check Singular.Shared.semantic
#print axioms Singular.Shared.semantic
#check Singular.Shared.equivalent
#print axioms Singular.Shared.equivalent
#check Singular.Shared.plateau
#print axioms Singular.Shared.plateau
#check SingularProduct.smallCollection
#print axioms SingularProduct.smallCollection
#check SingularProduct.collectVisible
#print axioms SingularProduct.collectVisible
#check SingularProduct.exactDomain
#print axioms SingularProduct.exactDomain
#check SingularProduct.levelsVisible
#print axioms SingularProduct.levelsVisible
#check Singular.Ladder.guardValue
#print axioms Singular.Ladder.guardValue
#check Singular.Ladder.advanceEq
#print axioms Singular.Ladder.advanceEq
#check Singular.Ladder.contain
#print axioms Singular.Ladder.contain
#check Singular.Ladder.only
#print axioms Singular.Ladder.only
#check Singular.Ladder.normalize
#print axioms Singular.Ladder.normalize
#check Singular.Missing.columns
#print axioms Singular.Missing.columns
#check Singular.Missing.mix
#print axioms Singular.Missing.mix
#check Singular.Missing.diagonal
#print axioms Singular.Missing.diagonal
#check Singular.Missing.missing
#print axioms Singular.Missing.missing
#check Singular.Missing.newReal
#print axioms Singular.Missing.newReal
#check Singular.Bound.canonical
#print axioms Singular.Bound.canonical
#check Singular.Bound.identify
#print axioms Singular.Bound.identify
#check Singular.Bound.limitEq
#print axioms Singular.Bound.limitEq
#check Singular.Bound.closedEq
#print axioms Singular.Bound.closedEq
#check Singular.Transfer.relative
#print axioms Singular.Transfer.relative
#check Singular.Transfer.ordinary
#print axioms Singular.Transfer.ordinary
#check Singular.Transfer.response
#print axioms Singular.Transfer.response
#check Singular.Transfer.overH
#print axioms Singular.Transfer.overH
#check Singular.Transfer.boolean
#print axioms Singular.Transfer.boolean
#check Singular.Transfer.reduction
#print axioms Singular.Transfer.reduction
#print Singular.Shared.tau
#print Singular.Shared.matrix
#print Singular.Read.Catalogue
#print Singular.Read.Queries
#print Singular.Transfer.Coverage
#print Singular.Bound.closed
#print Singular.Bound.limit
#print Singular.Bound.criterion
#print Singular.Bound.iterate
#print Singular.Godel.coversM

#check Singular.Godel.countImage
#print axioms Singular.Godel.countImage
#check Singular.Write.cone_iff
#print axioms Singular.Write.cone_iff
#check Singular.Write.ignore
#print axioms Singular.Write.ignore
#check Singular.Write.order_iff
#print axioms Singular.Write.order_iff
#check Singular.Recipe.activeEval
#print axioms Singular.Recipe.activeEval
#check Singular.Recipe.activeAt
#print axioms Singular.Recipe.activeAt
#check Singular.Recipe.conditionSmall
#print axioms Singular.Recipe.conditionSmall
#check Singular.Recipe.conditionVal
#print axioms Singular.Recipe.conditionVal
#check Singular.Recipe.value_eq
#print axioms Singular.Recipe.value_eq
#check Singular.Recipe.value_mem
#print axioms Singular.Recipe.value_mem
#check Singular.Recipe.valueSmall
#print axioms Singular.Recipe.valueSmall
#check Singular.Recipe.unique
#print axioms Singular.Recipe.unique
#check Singular.Recipe.evalExists
#print axioms Singular.Recipe.evalExists
#check Singular.Recipe.meaning
#print axioms Singular.Recipe.meaning
#check Singular.Recipe.translated
#print axioms Singular.Recipe.translated
#check Singular.Recipe.descend
#print axioms Singular.Recipe.descend
#check Singular.Recipe.room
#print axioms Singular.Recipe.room
#check Singular.Recipe.bagSize
#print axioms Singular.Recipe.bagSize
#check Singular.Recipe.forwardAt
#print axioms Singular.Recipe.forwardAt
#check Singular.Recipe.backAt
#print axioms Singular.Recipe.backAt
#check Singular.Recipe.atLink
#print axioms Singular.Recipe.atLink
#check Singular.Recipe.everyAt
#print axioms Singular.Recipe.everyAt
#check Singular.Recipe.evalAt
#print axioms Singular.Recipe.evalAt
#check Singular.Recipe.resultEval
#print axioms Singular.Recipe.resultEval
#check Singular.Recipe.traceOf
#print axioms Singular.Recipe.traceOf
#check Singular.Recipe.receiptAt
#print axioms Singular.Recipe.receiptAt
#check Singular.Recipe.covers
#print axioms Singular.Recipe.covers
#check Singular.Recipe.recover
#print axioms Singular.Recipe.recover
#check Singular.Recipe.consequence
#print axioms Singular.Recipe.consequence
#check Singular.Recipe.plateau
#print axioms Singular.Recipe.plateau
#check Singular.Recipe.coverage
#print axioms Singular.Recipe.coverage
#check Singular.Recipe.instanceFor
#print axioms Singular.Recipe.instanceFor
#print Singular.Recipe.GroundL
#print Singular.Recipe.Source
#print Singular.Recipe.sentence
#print Singular.Recipe.receipt
#print Singular.Recipe.resultM
#print Singular.Recipe.origin
#print Singular.Recipe.core
#print Singular.Recipe.evalM
#print Singular.Recipe.everyM
#print Singular.Recipe.matchM
#print Singular.Recipe.condition
#print Singular.Recipe.clause
#print Singular.Recipe.translate
#check Singular.Godel.generate
#print axioms Singular.Godel.generate
#check Singular.Ranks.onto
#print axioms Singular.Ranks.onto
#check Singular.Ranks.list_iff
#print axioms Singular.Ranks.list_iff
#check Singular.Ranks.rankExact
#print axioms Singular.Ranks.rankExact
#check Singular.Ranks.rankExists
#print axioms Singular.Ranks.rankExists
#check Singular.Ranks.programExact
#print axioms Singular.Ranks.programExact
#check Singular.Ranks.programExists
#print axioms Singular.Ranks.programExists
#check Singular.Ranks.synProgram
#print axioms Singular.Ranks.synProgram
#check Singular.Ranks.Local.shrink
#print axioms Singular.Ranks.Local.shrink
#check Singular.Ranks.siteLocal
#print axioms Singular.Ranks.siteLocal
#check Singular.Ranks.gives
#print axioms Singular.Ranks.gives
#check Singular.Ranks.ranksTo
#print axioms Singular.Ranks.ranksTo
#check Singular.Ranks.Local.step
#print axioms Singular.Ranks.Local.step
#check Singular.Rows.odd_iff
#print axioms Singular.Rows.odd_iff
#check Singular.Rows.place_iff
#print axioms Singular.Rows.place_iff
#check Singular.Rows.flag_iff
#print axioms Singular.Rows.flag_iff
#check Singular.Rows.cell_iff
#print axioms Singular.Rows.cell_iff
#check Singular.Rows.allow_iff
#print axioms Singular.Rows.allow_iff
#check Singular.Rows.must_iff
#print axioms Singular.Rows.must_iff
#check Singular.Rows.same_iff
#print axioms Singular.Rows.same_iff
#check Singular.Rows.conflict_iff
#print axioms Singular.Rows.conflict_iff
#check Singular.Rows.catalogue
#print axioms Singular.Rows.catalogue
#check Singular.Rows.basic_iff
#print axioms Singular.Rows.basic_iff
#check Singular.Rows.Models.shape
#print axioms Singular.Rows.Models.shape
#check Singular.Rows.Models.complete
#print axioms Singular.Rows.Models.complete
#check Singular.Rows.support_iff
#print axioms Singular.Rows.support_iff
#check Singular.Rows.sliceCode
#print axioms Singular.Rows.sliceCode
#check Singular.Rows.deck_iff
#print axioms Singular.Rows.deck_iff
#check Singular.Rows.independent_iff
#print axioms Singular.Rows.independent_iff
#check Singular.Rows.twice_iff
#print axioms Singular.Rows.twice_iff
#check Singular.Rows.synTwice
#print axioms Singular.Rows.synTwice
#check Singular.Rows.synTest
#print axioms Singular.Rows.synTest
#check Singular.Rows.test_iff
#print axioms Singular.Rows.test_iff
#check Singular.Rows.presentation
#print axioms Singular.Rows.presentation
#check Singular.Rows.selectedExists
#print axioms Singular.Rows.selectedExists
#check Singular.Rows.selectedUnique
#print axioms Singular.Rows.selectedUnique
#check Singular.Rows.chosenForest
#print axioms Singular.Rows.chosenForest
#check Singular.Rows.expressed
#print axioms Singular.Rows.expressed
#check Singular.Rows.reads
#print axioms Singular.Rows.reads
#check Singular.Rows.constructed
#print axioms Singular.Rows.constructed
#check Singular.powerGCH
#print axioms Singular.powerGCH
#check Singular.groundArithmetic
#print axioms Singular.groundArithmetic
#check Singular.atLimit
#print axioms Singular.atLimit
#check SingularProduct.directedComplete
#print axioms SingularProduct.directedComplete
#check SingularProduct.fromDerived
#print axioms SingularProduct.fromDerived
#check SingularProduct.broad
#print axioms SingularProduct.broad
#check SingularProduct.external
#print axioms SingularProduct.external
#check Singular.SingularHeight.implication
#print axioms Singular.SingularHeight.implication
#check Singular.SingularHeight.visible
#print axioms Singular.SingularHeight.visible
#check Singular.SingularHeight.onGround
#print axioms Singular.SingularHeight.onGround
#check Singular.SingularHeight.combined
#print axioms Singular.SingularHeight.combined
#check Singular.SingularHeight.existence
#print axioms Singular.SingularHeight.existence
#print Singular.SingularHeight.tau
#print Singular.SingularHeight.InL
#print Singular.SingularHeight.Determines
#print Singular.SingularHeight.Realizes
#print Singular.SingularHeight.Forceable
#print SingularProduct.Published
#print SingularProduct.Derived
#print SingularProduct.ChainComplete
#print SingularProduct.Forest
#print Singular.Rows.queries
#print Singular.Rows.tests
#print Singular.Rows.Conflict
#print Singular.Rows.Consult
#print Singular.Rows.Selected
#print Singular.Rows.Test
#print Singular.Rows.Twice
#print Singular.Rows.IndependentM
#print Singular.Ranks.Program
#print Singular.Ranks.Ranking
#print Singular.Ranks.listing
#print Singular.Syntax.Built
#print Singular.Syntax.base
#check Singular.Orders.gets
#print axioms Singular.Orders.gets
#check Singular.Orders.raw_iff
#print axioms Singular.Orders.raw_iff
#check Singular.Orders.out_iff
#print axioms Singular.Orders.out_iff
#check Singular.Orders.at_onto
#print axioms Singular.Orders.at_onto
#check Singular.Orders.size
#print axioms Singular.Orders.size
#check Singular.Orders.Listing.orderType
#print axioms Singular.Orders.Listing.orderType
#check Singular.Orders.exactCut
#print axioms Singular.Orders.exactCut
#check Singular.Orders.buildCut
#print axioms Singular.Orders.buildCut
#check Singular.Orders.good
#print axioms Singular.Orders.good
#check Singular.Orders.existsInitial
#print axioms Singular.Orders.existsInitial
#check Singular.Orders.inH
#print axioms Singular.Orders.inH
#check Singular.Orders.yes
#print axioms Singular.Orders.yes
#check Singular.Orders.negative
#print axioms Singular.Orders.negative
#check Singular.Orders.proofFor
#print axioms Singular.Orders.proofFor
#check Singular.Orders.bothOrders
#print axioms Singular.Orders.bothOrders
#check Singular.SingularHeight.conclusions
#print axioms Singular.SingularHeight.conclusions
#check Singular.SingularHeight.actual
#print axioms Singular.SingularHeight.actual
#check Singular.SingularHeight.overL
#print axioms Singular.SingularHeight.overL
#check Singular.SingularHeight.singular
#print axioms Singular.SingularHeight.singular
#check Singular.Powers.shrinkNames
#print axioms Singular.Powers.shrinkNames
#check Singular.Powers.enumerate
#print axioms Singular.Powers.enumerate
#check Singular.Powers.many
#print axioms Singular.Powers.many
#check Singular.Powers.reals
#print axioms Singular.Powers.reals
#check Singular.Powers.powerValues
#print axioms Singular.Powers.powerValues
#check Singular.Powers.targetEq
#print axioms Singular.Powers.targetEq
#check Singular.Powers.equalityValue
#print axioms Singular.Powers.equalityValue
#check Singular.Powers.plateau
#print axioms Singular.Powers.plateau
#check Singular.SingularHeight.witnessed
#print axioms Singular.SingularHeight.witnessed
#check Singular.SingularHeight.localTheorem
#print axioms Singular.SingularHeight.localTheorem
#check Singular.SingularHeight.verifiedParts
#print axioms Singular.SingularHeight.verifiedParts
#check Singular.SingularHeight.existsSentence
#print axioms Singular.SingularHeight.existsSentence
#print Singular.Orders.Good
#print Singular.Orders.Both
#print Singular.Orders.D
#print Singular.Orders.encode
#print Singular.Orders.Gets
#print Singular.Orders.Raw
#print Singular.Orders.Output
#print Singular.Orders.Cut
#print Singular.Orders.segments
#print Singular.Orders.comparison
#print Singular.Orders.Project
#print Singular.Orders.Sign
#print Singular.Powers.equality
#print Singular.Powers.target
#print Singular.Powers.coordinate
#print Singular.SingularHeight.Consequences
#print Singular.SingularHeight.Witness
#print Singular.V
#print Singular.Subsets
#print Singular.top
#print Singular.K
#print SingularProduct.ExactPreservation
#print Continuum.SmallName.Internal.compare
#check Singular.Absolute.groundParts
#print axioms Singular.Absolute.groundParts
#check Singular.Absolute.groundTriple
#print axioms Singular.Absolute.groundTriple
#check Singular.Absolute.soundRaw
#print axioms Singular.Absolute.soundRaw
#check Singular.Absolute.completeRaw
#print axioms Singular.Absolute.completeRaw
#check Singular.Absolute.opExact
#print axioms Singular.Absolute.opExact
#check Singular.Absolute.lower
#print axioms Singular.Absolute.lower
#check Singular.Absolute.upper
#print axioms Singular.Absolute.upper
#check Singular.Absolute.buildExact
#print axioms Singular.Absolute.buildExact
#check Singular.Absolute.traceExact
#print axioms Singular.Absolute.traceExact
#check Singular.Absolute.markerExact
#print axioms Singular.Absolute.markerExact
#check Singular.Absolute.valPacked
#print axioms Singular.Absolute.valPacked
#check Singular.Absolute.val_mem
#print axioms Singular.Absolute.val_mem
#check Singular.Absolute.activeExact
#print axioms Singular.Absolute.activeExact
#check Singular.Absolute.evalExact
#print axioms Singular.Absolute.evalExact
#check Singular.Absolute.evalTotal
#print axioms Singular.Absolute.evalTotal
#check Singular.Absolute.translatedEq
#print axioms Singular.Absolute.translatedEq
#check Singular.Absolute.ontoItem
#print axioms Singular.Absolute.ontoItem
#check Singular.Absolute.localProgram
#print axioms Singular.Absolute.localProgram
#check Singular.Absolute.originExact
#print axioms Singular.Absolute.originExact
#check Singular.Absolute.itemExact
#print axioms Singular.Absolute.itemExact
#check Singular.Absolute.recordExact
#print axioms Singular.Absolute.recordExact
#check Continuum.FiniteHeight.Transfinite.ListAt.order_type
#print axioms Continuum.FiniteHeight.Transfinite.ListAt.order_type
#check Continuum.FiniteHeight.Transfinite.ListAt.least
#print axioms Continuum.FiniteHeight.Transfinite.ListAt.least
#check Continuum.FiniteHeight.Transfinite.ListAt.prefix_sound
#print axioms Continuum.FiniteHeight.Transfinite.ListAt.prefix_sound
#check Continuum.FiniteHeight.Transfinite.ListAt.prefix_complete
#print axioms Continuum.FiniteHeight.Transfinite.ListAt.prefix_complete
#check Continuum.FiniteHeight.Transfinite.ListAt.segments
#print axioms Continuum.FiniteHeight.Transfinite.ListAt.segments
#check Continuum.FiniteHeight.Transfinite.ListAt.signs
#print axioms Continuum.FiniteHeight.Transfinite.ListAt.signs
#check Continuum.FiniteHeight.Transfinite.ListAt.as_relation
#print axioms Continuum.FiniteHeight.Transfinite.ListAt.as_relation
#check Continuum.FiniteHeight.Transfinite.ListAt.as_function
#print axioms Continuum.FiniteHeight.Transfinite.ListAt.as_function
#check Continuum.FiniteHeight.Transfinite.ListAt.good
#print axioms Continuum.FiniteHeight.Transfinite.ListAt.good
#check Singular.ForcedOrders.domainEqH
#print axioms Singular.ForcedOrders.domainEqH
#check Singular.ForcedOrders.check_iff
#print axioms Singular.ForcedOrders.check_iff
#check Singular.ForcedOrders.sound
#print axioms Singular.ForcedOrders.sound
#check Singular.ForcedOrders.complete
#print axioms Singular.ForcedOrders.complete
#check Singular.ForcedOrders.certified
#print axioms Singular.ForcedOrders.certified
#check Singular.ForcedOrders.subsetSmall
#print axioms Singular.ForcedOrders.subsetSmall
#check Singular.ForcedOrders.large
#print axioms Singular.ForcedOrders.large
#check Singular.ForcedOrders.hit
#print axioms Singular.ForcedOrders.hit
#check Singular.ForcedOrders.list
#print axioms Singular.ForcedOrders.list
#check Singular.ForcedOrders.good
#print axioms Singular.ForcedOrders.good
#check Singular.SingularHeight.bothForced
#print axioms Singular.SingularHeight.bothForced
#check Singular.SingularHeight.concrete
#print axioms Singular.SingularHeight.concrete
#check Singular.SingularHeight.localGround
#print axioms Singular.SingularHeight.localGround
#check Singular.SingularHeight.main
#print axioms Singular.SingularHeight.main
#check Singular.SingularHeight.singularTheorem
#print axioms Singular.SingularHeight.singularTheorem
#print Singular.Absolute.item
#print Singular.Absolute.getM
#print Singular.Absolute.valid
#print Singular.Absolute.weight
#print Singular.Absolute.val
#print Singular.ForcedOrders.output
#print Singular.ForcedOrders.row
#print Singular.ForcedOrders.passes
#print Singular.ForcedOrders.chooseM
#print Singular.ForcedOrders.body
#print Singular.ForcedOrders.formula
#print Singular.ForcedOrders.evaluation
#print Singular.ForcedOrders.Check
#print Singular.ForcedOrders.space
#print Continuum.FiniteHeight.Transfinite.Positions
#print Continuum.FiniteHeight.Transfinite.ListAt
#print Continuum.FiniteHeight.Transfinite.ListAt.earlier
#print Continuum.FiniteHeight.Transfinite.ListAt.first
#print Continuum.FiniteHeight.Transfinite.ListAt.initial
#print Continuum.FiniteHeight.Transfinite.Certified
#print Continuum.FiniteHeight.Transfinite.segment
#print Continuum.FiniteHeight.Transfinite.GoodAt
#print Continuum.FiniteHeight.Transfinite.powerDomain
#print Continuum.FiniteHeight.Transfinite.topSet
#print Continuum.FiniteHeight.Transfinite.query
#print Continuum.FiniteHeight.Transfinite.comparison
#print Singular.SingularHeight.BothForced
#print Singular.SingularHeight.FullWitness
#print Singular.SingularHeight.CanForce
#print Continuum.FiniteHeight.Prefix.formula
#print Continuum.FiniteHeight.Catalog.positive
#print Continuum.FiniteHeight.Catalog.negative
#print Continuum.SmallName.hereditary
#print Continuum.SmallName.existsIn
#check Singular.Inner.encode
#print axioms Singular.Inner.encode
#check Singular.Inner.recover
#print axioms Singular.Inner.recover
#check Singular.Inner.localH
#print axioms Singular.Inner.localH
#check Singular.Inner.localIff
#print axioms Singular.Inner.localIff
#check Singular.Inner.original
#print axioms Singular.Inner.original
#check Singular.Obstructions.noCover
#print axioms Singular.Obstructions.noCover
#check Singular.Obstructions.persistence
#print axioms Singular.Obstructions.persistence
#check Singular.Obstructions.necessary
#print axioms Singular.Obstructions.necessary
#check Singular.Obstructions.impossible
#print axioms Singular.Obstructions.impossible
#check Singular.Obstructions.swapLists
#print axioms Singular.Obstructions.swapLists
#check Singular.Obstructions.avoids
#print axioms Singular.Obstructions.avoids
#check Singular.Obstructions.disagreement
#print axioms Singular.Obstructions.disagreement
#check Singular.Obstructions.noCofinal
#print axioms Singular.Obstructions.noCofinal
#check Singular.Obstructions.firstSingular
#print axioms Singular.Obstructions.firstSingular
#check Singular.Inner.edgeTest_exact
#print axioms Singular.Inner.edgeTest_exact
#check Singular.Inner.innerValue
#print axioms Singular.Inner.innerValue
#check Singular.Inner.covered
#print axioms Singular.Inner.covered
#check Singular.Obstructions.powerExact
#print axioms Singular.Obstructions.powerExact
#check Singular.Obstructions.smallPower
#print axioms Singular.Obstructions.smallPower
#check Singular.Obstructions.omission
#print axioms Singular.Obstructions.omission
#check Singular.Obstructions.noSentence
#print axioms Singular.Obstructions.noSentence
#check Singular.Obstructions.noTau
#print axioms Singular.Obstructions.noTau
#check Singular.Obstructions.earlier
#print axioms Singular.Obstructions.earlier
#check Singular.Obstructions.noEarlier
#print axioms Singular.Obstructions.noEarlier
#check Singular.Obstructions.unbounded
#print axioms Singular.Obstructions.unbounded
#check SingularHull.boundCatalog
#print axioms SingularHull.boundCatalog
#print Singular.PowerL
#print Singular.Inner.Square
#print Singular.Inner.Collapse
#print Singular.Inner.Jech
#print Singular.Inner.Separate
#print Singular.Inner.InnerZF
#print Singular.Inner.ModelTheorem
#print Singular.Inner.edgeTest
#print Singular.Obstructions.Measurable
#print Singular.Obstructions.Reflects
#print Singular.Obstructions.Martin
#print Singular.Obstructions.Unbounded
#print Singular.Obstructions.powerTest
#print Singular.Shared.receipt
#print Singular.Recipe.receipt
#print Singular.Read.formula
#print Continuum.Preparation.Preserved
#print Continuum.SmallName.Internal.compare
#print SingularHull.Determines
#check Singular.Factors.denseRegular
#print axioms Singular.Factors.denseRegular
#check Singular.Factors.baseModel
#print axioms Singular.Factors.baseModel
#check Singular.Factors.number
#print axioms Singular.Factors.number
#check Singular.Factors.ontoBits
#print axioms Singular.Factors.ontoBits
#check Singular.Factors.denseBase
#print axioms Singular.Factors.denseBase
#check Singular.Factors.exactImage
#print axioms Singular.Factors.exactImage
#check Singular.Factors.member
#print axioms Singular.Factors.member
#check Singular.Factors.belongs
#print axioms Singular.Factors.belongs
#check Singular.Factors.edge
#print axioms Singular.Factors.edge
#check Singular.Factors.readEdge
#print axioms Singular.Factors.readEdge
#check Singular.Factors.label
#print axioms Singular.Factors.label
#check Singular.Factors.reflects
#print axioms Singular.Factors.reflects
#check Singular.Factors.typed
#print axioms Singular.Factors.typed
#check Singular.Factors.refl
#print axioms Singular.Factors.refl
#check Singular.Factors.trans
#print axioms Singular.Factors.trans
#check Singular.Factors.existsTail
#print axioms Singular.Factors.existsTail
#check Singular.Factors.sizeTail
#print axioms Singular.Factors.sizeTail
#check Singular.Factors.embed_le
#print axioms Singular.Factors.embed_le
#check Singular.Factors.embed_inj
#print axioms Singular.Factors.embed_inj
#check Singular.Factors.embed_dense
#print axioms Singular.Factors.embed_dense
#check Singular.Factors.embed_compatible
#print axioms Singular.Factors.embed_compatible
#check Singular.Factors.presentation
#print axioms Singular.Factors.presentation
#check Singular.Factors.adjunction
#print axioms Singular.Factors.adjunction
#check Singular.Factors.top_iff
#print axioms Singular.Factors.top_iff
#check Singular.Factors.reflected
#print axioms Singular.Factors.reflected
#check Singular.Factors.belowBase
#print axioms Singular.Factors.belowBase
#check Singular.Factors.atStep
#print axioms Singular.Factors.atStep
#check Singular.Factors.hitStep
#print axioms Singular.Factors.hitStep
#check Singular.Factors.final_top
#print axioms Singular.Factors.final_top
#check Singular.Factors.relative
#print axioms Singular.Factors.relative
#check Singular.Factors.universal
#print axioms Singular.Factors.universal
#check Singular.Factors.allBases
#print axioms Singular.Factors.allBases
#check Singular.Factors.cohenIntermediate
#print axioms Singular.Factors.cohenIntermediate
#check Singular.Factors.localIntermediate
#print axioms Singular.Factors.localIntermediate
#check ContinuumChoice.project_read
#print axioms ContinuumChoice.project_read
#check ContinuumChoice.project_inflate
#print axioms ContinuumChoice.project_inflate
#check ContinuumChoice.read_inflate
#print axioms ContinuumChoice.read_inflate
#check Singular.LiftMeasure.concentrated
#print axioms Singular.LiftMeasure.concentrated
#check Singular.LiftMeasure.almost
#print axioms Singular.LiftMeasure.almost
#check Singular.LiftMeasure.exactMean
#print axioms Singular.LiftMeasure.exactMean
#check Singular.LiftMeasure.constMean
#print axioms Singular.LiftMeasure.constMean
#check Singular.LiftMeasure.pointMean
#print axioms Singular.LiftMeasure.pointMean
#check Singular.LiftMeasure.compMean
#print axioms Singular.LiftMeasure.compMean
#check Singular.LiftMeasure.infMean
#print axioms Singular.LiftMeasure.infMean
#check Singular.LiftMeasure.respects
#print axioms Singular.LiftMeasure.respects
#check Singular.LiftMeasure.preserved
#print axioms Singular.LiftMeasure.preserved
#check Singular.LiftMeasure.power
#print axioms Singular.LiftMeasure.power
#check Singular.LiftMeasure.typed
#print axioms Singular.LiftMeasure.typed
#check Singular.LiftMeasure.belongs
#print axioms Singular.LiftMeasure.belongs
#check Singular.LiftMeasure.written
#print axioms Singular.LiftMeasure.written
#check Singular.LiftMeasure.readMeasure
#print axioms Singular.LiftMeasure.readMeasure
#check Singular.LiftMeasure.upward
#print axioms Singular.LiftMeasure.upward
#check Singular.LiftMeasure.onWrite
#print axioms Singular.LiftMeasure.onWrite
#check Singular.LiftMeasure.everywhere
#print axioms Singular.LiftMeasure.everywhere
#check Singular.LiftMeasure.nowhere
#print axioms Singular.LiftMeasure.nowhere
#check Singular.LiftMeasure.single
#print axioms Singular.LiftMeasure.single
#check Singular.LiftMeasure.complement
#print axioms Singular.LiftMeasure.complement
#check Singular.LiftMeasure.intersection
#print axioms Singular.LiftMeasure.intersection
#check Singular.LiftMeasure.entryAt
#print axioms Singular.LiftMeasure.entryAt
#check Singular.LiftMeasure.rowLarge
#print axioms Singular.LiftMeasure.rowLarge
#check Singular.LiftMeasure.internalComplete
#print axioms Singular.LiftMeasure.internalComplete
#check Singular.LiftMeasure.actualFamily
#print axioms Singular.LiftMeasure.actualFamily
#check Singular.LiftMeasure.afterSmall
#print axioms Singular.LiftMeasure.afterSmall
#check Singular.LiftMeasure.survives
#print axioms Singular.LiftMeasure.survives
#print Singular.Factors.DenseImage
#print Singular.Factors.Add
#print Singular.Factors.restrictBits
#print Singular.Factors.toBase
#print Singular.Factors.point
#print Singular.Factors.tail
#print Singular.Factors.graph
#print Singular.Factors.leName
#print Singular.Factors.Step
#print Singular.Factors.embed
#print Singular.Factors.Presentation
#print Singular.Factors.throughout
#print Singular.Factors.finalTruth
#print Singular.Factors.Throughout
#print Singular.Factors.CohenBase
#print Singular.Factors.UniversalWitness
#print ContinuumChoice.Closed
#print ContinuumChoice.Positive
#print ContinuumChoice.project
#print Singular.LiftMeasure.Measure
#print Singular.LiftMeasure.mean
#print Singular.LiftMeasure.coords
#print Singular.LiftMeasure.lifted
#print Singular.LiftMeasure.FamilyAt
#print Singular.LiftMeasure.entry
#print Singular.LiftMeasure.Intersects
#print Singular.LiftMeasure.Lifted
#print Singular.LiftMeasure.UnboundedAfter
#check SingularProduct.Gaps.preserveCC
#print axioms SingularProduct.Gaps.preserveCC
#check SingularProduct.Gaps.noBranch
#print axioms SingularProduct.Gaps.noBranch
#check SingularProduct.Moving.sequence
#print axioms SingularProduct.Moving.sequence
#check SingularProduct.Moving.late
#print axioms SingularProduct.Moving.late
#check SingularProduct.Moving.Scale.gap
#print axioms SingularProduct.Moving.Scale.gap
#check SingularProduct.Moving.Scale.skipped
#print axioms SingularProduct.Moving.Scale.skipped
#check SingularProduct.Moving.separateReg
#print axioms SingularProduct.Moving.separateReg
#check SingularProduct.Moving.shortKnaster
#print axioms SingularProduct.Moving.shortKnaster
#check SingularProduct.Moving.cohenCC
#print axioms SingularProduct.Moving.cohenCC
#check SingularProduct.Moving.ladder
#print axioms SingularProduct.Moving.ladder
#check SingularProduct.Moving.knaster
#print axioms SingularProduct.Moving.knaster
#check SingularProduct.Moving.missing
#print axioms SingularProduct.Moving.missing
#check SingularProduct.Moving.noSecond
#print axioms SingularProduct.Moving.noSecond
#check SingularProduct.Moving.unselected
#print axioms SingularProduct.Moving.unselected
#check SingularProduct.Moving.earlyCC
#print axioms SingularProduct.Moving.earlyCC
#check SingularProduct.Moving.belowRegular
#print axioms SingularProduct.Moving.belowRegular
#check SingularProduct.Moving.aboveQ
#print axioms SingularProduct.Moving.aboveQ
#check SingularProduct.Moving.size
#print axioms SingularProduct.Moving.size
#check SingularProduct.Moving.makeFamily
#print axioms SingularProduct.Moving.makeFamily
#check SingularProduct.Moving.table
#print axioms SingularProduct.Moving.table
#check SingularProduct.Moving.Scale.pastSmall
#print axioms SingularProduct.Moving.Scale.pastSmall
#check SingularProduct.Moving.Scale.line
#print axioms SingularProduct.Moving.Scale.line
#check SingularProduct.Moving.Scale.down
#print axioms SingularProduct.Moving.Scale.down
#check SingularProduct.Moving.Scale.activeLabels
#print axioms SingularProduct.Moving.Scale.activeLabels
#check SingularProduct.Moving.singleCC
#print axioms SingularProduct.Moving.singleCC
#check SingularProduct.Moving.belongs
#print axioms SingularProduct.Moving.belongs
#check SingularProduct.Moving.high
#print axioms SingularProduct.Moving.high
#check SingularProduct.Moving.ruledOut
#print axioms SingularProduct.Moving.ruledOut
#check SingularProduct.Moving.second
#print axioms SingularProduct.Moving.second
#check SingularProduct.Moving.Page.sorted
#print axioms SingularProduct.Moving.Page.sorted
#check SingularProduct.Moving.Book.later
#print axioms SingularProduct.Moving.Book.later
#check SingularProduct.Moving.Book.realPage
#print axioms SingularProduct.Moving.Book.realPage
#check SingularProduct.Moving.Book.marker
#print axioms SingularProduct.Moving.Book.marker
#check SingularProduct.Moving.Book.totalCells
#print axioms SingularProduct.Moving.Book.totalCells
#check SingularProduct.Moving.Scale.covers
#print axioms SingularProduct.Moving.Scale.covers
#check SingularProduct.Moving.Selector.reach
#print axioms SingularProduct.Moving.Selector.reach
#check SingularProduct.Moving.Selector.valid
#print axioms SingularProduct.Moving.Selector.valid
#check SingularProduct.Moving.eraseLift
#print axioms SingularProduct.Moving.eraseLift
#check SingularProduct.Moving.Selector.respects
#print axioms SingularProduct.Moving.Selector.respects
#check SingularProduct.Moving.Book.onlySide
#print axioms SingularProduct.Moving.Book.onlySide
#check SingularProduct.Moving.Book.agree
#print axioms SingularProduct.Moving.Book.agree
#check SingularProduct.Moving.Book.signs
#print axioms SingularProduct.Moving.Book.signs
#check SingularProduct.Moving.Book.againstRaw
#print axioms SingularProduct.Moving.Book.againstRaw
#check SingularProduct.Moving.Book.cells
#print axioms SingularProduct.Moving.Book.cells
#check SingularProduct.Moving.Book.unique
#print axioms SingularProduct.Moving.Book.unique
#check SingularProduct.Moving.View.coverAt
#print axioms SingularProduct.Moving.View.coverAt
#check SingularProduct.Moving.View.exactImage
#print axioms SingularProduct.Moving.View.exactImage
#check SingularProduct.Moving.Book.valid_iff
#print axioms SingularProduct.Moving.Book.valid_iff
#check SingularProduct.Moving.Selector.generates
#print axioms SingularProduct.Moving.Selector.generates
#check SingularProduct.Moving.Selector.exact
#print axioms SingularProduct.Moving.Selector.exact
#check SingularProduct.Moving.Selector.small
#print axioms SingularProduct.Moving.Selector.small
#check SingularProduct.Moving.Selector.regular
#print axioms SingularProduct.Moving.Selector.regular
#check SingularProduct.Moving.wire
#print axioms SingularProduct.Moving.wire
#check SingularProduct.Moving.readCohen
#print axioms SingularProduct.Moving.readCohen
#check SingularProduct.Moving.separated
#print axioms SingularProduct.Moving.separated
#check SingularProduct.Moving.baseValues
#print axioms SingularProduct.Moving.baseValues
#check SingularProduct.Moving.col
#print axioms SingularProduct.Moving.col
#check SingularProduct.Moving.start
#print axioms SingularProduct.Moving.start
#check SingularProduct.Moving.ontoStart
#print axioms SingularProduct.Moving.ontoStart
#check SingularProduct.Moving.distinct
#print axioms SingularProduct.Moving.distinct
#check SingularProduct.Moving.result
#print axioms SingularProduct.Moving.result
#check SingularProduct.Moving.model
#print axioms SingularProduct.Moving.model
#check SingularProduct.Moving.construct
#print axioms SingularProduct.Moving.construct
#check SingularProduct.Moving.uniform
#print axioms SingularProduct.Moving.uniform
#print SingularProduct.Moving.Scale
#print SingularProduct.Moving.Arithmetic
#print SingularProduct.Moving.Forest
#print SingularProduct.Moving.Published
#print SingularProduct.Moving.Correct
#print SingularProduct.Moving.Sound
#print SingularProduct.Moving.Table
#print SingularProduct.Moving.rows
#print SingularProduct.Moving.selected
#print SingularProduct.Moving.Total
#print SingularProduct.Moving.Prefix
#print SingularProduct.Moving.history
#print SingularProduct.Moving.place
#print SingularProduct.Moving.Scale.Active
#print SingularProduct.Moving.Page
#print SingularProduct.Moving.Page.first
#print SingularProduct.Moving.Page.actual
#print SingularProduct.Moving.Page.key
#print SingularProduct.Moving.Book
#print SingularProduct.Moving.Book.Valid
#print SingularProduct.Moving.Selector.raw
#print SingularProduct.Moving.Selector.produce
#print SingularProduct.Moving.Selector.algebra
#print SingularProduct.Moving.View
#print SingularProduct.Moving.Selector.Visible
#print SingularProduct.Moving.Selector.Exact
#print SingularProduct.Moving.Sep
#print SingularProduct.Moving.Base
#print SingularProduct.Moving.select
#print SingularProduct.Moving.startProjection
#print SingularProduct.Moving.Result
#check SingularProduct.Moving.Bound.pack
#print axioms SingularProduct.Moving.Bound.pack
#check SingularProduct.Moving.Bound.bound
#print axioms SingularProduct.Moving.Bound.bound
#check SingularProduct.Moving.Bound.freeze
#print axioms SingularProduct.Moving.Bound.freeze
#check SingularProduct.Moving.Bound.low
#print axioms SingularProduct.Moving.Bound.low
#check SingularProduct.Moving.Bound.largeOnto
#print axioms SingularProduct.Moving.Bound.largeOnto
#check SingularProduct.Moving.Bound.largeCof
#print axioms SingularProduct.Moving.Bound.largeCof
#check SingularProduct.Moving.relative
#print axioms SingularProduct.Moving.relative
#check SingularProduct.Moving.equality
#print axioms SingularProduct.Moving.equality
#check SingularProduct.Moving.sameBase
#print axioms SingularProduct.Moving.sameBase
#check SingularProduct.Moving.present
#print axioms SingularProduct.Moving.present
#check SingularProduct.Moving.factor
#print axioms SingularProduct.Moving.factor
#check SingularProduct.Moving.smallForcings
#print axioms SingularProduct.Moving.smallForcings
#check Singular.Wide.basic_iff
#print axioms Singular.Wide.basic_iff
#check Singular.Wide.Models.complete
#print axioms Singular.Wide.Models.complete
#check Singular.Wide.independent_iff
#print axioms Singular.Wide.independent_iff
#check Singular.Wide.twice_iff
#print axioms Singular.Wide.twice_iff
#check Singular.Wide.test_iff
#print axioms Singular.Wide.test_iff
#check Singular.Wide.selectedUnique
#print axioms Singular.Wide.selectedUnique
#check Singular.Wide.canonical
#print axioms Singular.Wide.canonical
#check Singular.Wide.page_iff
#print axioms Singular.Wide.page_iff
#check Singular.Wide.decode_iff
#print axioms Singular.Wide.decode_iff
#check Singular.Wide.pageDecode
#print axioms Singular.Wide.pageDecode
#check Singular.Wide.Zone.addressInj
#print axioms Singular.Wide.Zone.addressInj
#check Singular.Wide.Zone.conflict
#print axioms Singular.Wide.Zone.conflict
#check Singular.Wide.catalogue
#print axioms Singular.Wide.catalogue
#check Singular.Wide.Zone.localChecks
#print axioms Singular.Wide.Zone.localChecks
#check Singular.Wide.Zone.lawAt
#print axioms Singular.Wide.Zone.lawAt
#check Singular.Wide.Zone.validValue
#print axioms Singular.Wide.Zone.validValue
#check Singular.Wide.Zone.recordPacked
#print axioms Singular.Wide.Zone.recordPacked
#check Singular.Wide.Zone.literal
#print axioms Singular.Wide.Zone.literal
#check Singular.Wide.reads
#print axioms Singular.Wide.reads
#check Singular.Wide.readForcings
#print axioms Singular.Wide.readForcings
#print SingularProduct.Moving.Bound.Possible
#print SingularProduct.Moving.Bound.has
#print SingularProduct.Moving.Bound.surjection
#print SingularProduct.Moving.Bound.cofinalMap
#print SingularProduct.Moving.Relative
#print SingularProduct.Moving.EqualValues
#print SingularProduct.Moving.RelativePresentation
#print SingularProduct.Moving.Factor
#print Singular.Wide.Chosen
#print Singular.Wide.Selected
#print Singular.Wide.Test
#print Singular.Wide.Field
#print Singular.Wide.Zone.address
#print Singular.Wide.AllowedPage
#print Singular.Wide.Decode
#print Singular.Wide.Conflict
#print Singular.Wide.queries
#print Singular.Wide.Catalogue
#print Singular.Wide.Zone.laws
#print Singular.Wide.Zone.record
#print Singular.Wide.Literal
#check SingularProduct.Moving.Selector.restricts
#print axioms SingularProduct.Moving.Selector.restricts
#check SingularProduct.Moving.Selector.trimmed
#print axioms SingularProduct.Moving.Selector.trimmed
#check SingularProduct.Moving.Selector.askAt
#print axioms SingularProduct.Moving.Selector.askAt
#check SingularProduct.Moving.Selector.meetAllowed
#print axioms SingularProduct.Moving.Selector.meetAllowed
#check SingularProduct.Moving.Selector.compatibleTrim
#print axioms SingularProduct.Moving.Selector.compatibleTrim
#check SingularProduct.Moving.Selector.enough
#print axioms SingularProduct.Moving.Selector.enough
#check SingularProduct.Moving.Selector.viewCone
#print axioms SingularProduct.Moving.Selector.viewCone
#check SingularProduct.Moving.Selector.cone_iff
#print axioms SingularProduct.Moving.Selector.cone_iff
#check Singular.Wide.Tickets.conditionSmall
#print axioms Singular.Wide.Tickets.conditionSmall
#check Singular.Wide.Tickets.readCone
#print axioms Singular.Wide.Tickets.readCone
#check Singular.Wide.Tickets.conditionVal
#print axioms Singular.Wide.Tickets.conditionVal
#check Singular.Wide.Tickets.translated
#print axioms Singular.Wide.Tickets.translated
#check Singular.Wide.Tickets.evalAt
#print axioms Singular.Wide.Tickets.evalAt
#check Singular.Wide.Tickets.atHeight
#print axioms Singular.Wide.Tickets.atHeight
#check Singular.Wide.Tickets.receiptAt
#print axioms Singular.Wide.Tickets.receiptAt
#check Singular.Wide.Tickets.covers
#print axioms Singular.Wide.Tickets.covers
#check Singular.Wide.Fresh.keeps
#print axioms Singular.Wide.Fresh.keeps
#check Singular.Wide.Fresh.capacity
#print axioms Singular.Wide.Fresh.capacity
#check Singular.Wide.Fresh.newReal
#print axioms Singular.Wide.Fresh.newReal
#check Singular.Wide.Tickets.jointAt
#print axioms Singular.Wide.Tickets.jointAt
#check Singular.Wide.Param.relativeTruth
#print axioms Singular.Wide.Param.relativeTruth
#check Singular.Wide.Param.relative
#print axioms Singular.Wide.Param.relative
#check Singular.Wide.Param.claimEq
#print axioms Singular.Wide.Param.claimEq
#check Singular.Wide.Tickets.supply
#print axioms Singular.Wide.Tickets.supply
#check Singular.Wide.Param.answers
#print axioms Singular.Wide.Param.answers
#check Singular.Wide.Param.boolean
#print axioms Singular.Wide.Param.boolean
#check Singular.Wide.Param.forced
#print axioms Singular.Wide.Param.forced
#check Singular.Wide.Param.realizations
#print axioms Singular.Wide.Param.realizations
#check Singular.Wide.Param.recover
#print axioms Singular.Wide.Param.recover
#check Singular.Wide.Param.replies
#print axioms Singular.Wide.Param.replies
#check Singular.Wide.Param.obtains
#print axioms Singular.Wide.Param.obtains
#check Singular.Wide.Param.plateau
#print axioms Singular.Wide.Param.plateau
#check Singular.Wide.Ordering.gets
#print axioms Singular.Wide.Ordering.gets
#check Singular.Wide.Ordering.raw_iff
#print axioms Singular.Wide.Ordering.raw_iff
#check Singular.Wide.Ordering.out_iff
#print axioms Singular.Wide.Ordering.out_iff
#check Singular.Wide.Ordering.Listing.orderType
#print axioms Singular.Wide.Ordering.Listing.orderType
#check Singular.Wide.Ordering.good
#print axioms Singular.Wide.Ordering.good
#check Singular.Wide.Ordering.yes
#print axioms Singular.Wide.Ordering.yes
#check Singular.Wide.Ordering.negative
#print axioms Singular.Wide.Ordering.negative
#check Singular.Wide.Ordering.bothOrders
#print axioms Singular.Wide.Ordering.bothOrders
#check Singular.Wide.Param.reals
#print axioms Singular.Wide.Param.reals
#check Singular.Wide.Param.powerValues
#print axioms Singular.Wide.Param.powerValues
#check Singular.Wide.Param.conclusions
#print axioms Singular.Wide.Param.conclusions
#check Singular.Wide.Param.ready
#print axioms Singular.Wide.Param.ready
#check Singular.Wide.Param.parameterized
#print axioms Singular.Wide.Param.parameterized
#print SingularProduct.Moving.Selector.allowed
#print SingularProduct.Moving.Selector.asks
#print SingularProduct.Moving.Selector.Requires
#print Singular.Wide.Tickets.condition
#print Singular.Wide.Tickets.clause
#print Singular.Wide.Tickets.translate
#print Singular.Wide.Tickets.Supply
#print Singular.Wide.Param.Formula
#print Singular.Wide.Param.Formula.holds
#print Singular.Wide.Param.Formula.relative
#print Singular.Wide.Param.Formula.claim
#print Singular.Wide.Param.Formula.boolean
#print Singular.Wide.Param.phi
#print Singular.Wide.Param.Holds
#print Singular.Wide.Param.Realized
#print Singular.Wide.Param.Record
#print Singular.Wide.Ordering.Good
#print Singular.Wide.Ordering.Both
#print Singular.Wide.Ordering.Raw
#print Singular.Wide.Ordering.Cut
#print Singular.Wide.Param.Conclusions
#print Singular.Wide.Param.Plateau
#print Singular.Wide.Param.Ready
#print Singular.Wide.Param.Available
#check Continuum.FiniteHeight.Transfinite.localIndex
#print axioms Continuum.FiniteHeight.Transfinite.localIndex
#check Continuum.FiniteHeight.Transfinite.ListAt.goodLocal
#print axioms Continuum.FiniteHeight.Transfinite.ListAt.goodLocal
#check Singular.Wide.BooleanOrders.listedAt
#print axioms Singular.Wide.BooleanOrders.listedAt
#check Singular.Wide.BooleanOrders.localProgram
#print axioms Singular.Wide.BooleanOrders.localProgram
#check Singular.Wide.BooleanOrders.itemExact
#print axioms Singular.Wide.BooleanOrders.itemExact
#check Singular.Wide.BooleanOrders.recordExact
#print axioms Singular.Wide.BooleanOrders.recordExact
#check Singular.Wide.BooleanOrders.valPacked
#print axioms Singular.Wide.BooleanOrders.valPacked
#check Singular.Wide.BooleanOrders.graphPacked
#print axioms Singular.Wide.BooleanOrders.graphPacked
#check Singular.Wide.BooleanOrders.translatedEq
#print axioms Singular.Wide.BooleanOrders.translatedEq
#check Singular.Wide.BooleanOrders.domainEqH
#print axioms Singular.Wide.BooleanOrders.domainEqH
#check Singular.Wide.BooleanOrders.check_iff
#print axioms Singular.Wide.BooleanOrders.check_iff
#check Singular.Wide.BooleanOrders.sound
#print axioms Singular.Wide.BooleanOrders.sound
#check Singular.Wide.BooleanOrders.complete
#print axioms Singular.Wide.BooleanOrders.complete
#check Singular.Wide.BooleanOrders.certified
#print axioms Singular.Wide.BooleanOrders.certified
#check Singular.Wide.BooleanOrders.hit
#print axioms Singular.Wide.BooleanOrders.hit
#check Singular.Wide.BooleanOrders.list
#print axioms Singular.Wide.BooleanOrders.list
#check Singular.Wide.BooleanOrders.good
#print axioms Singular.Wide.BooleanOrders.good
#check Singular.Wide.BooleanOrders.bothAt
#print axioms Singular.Wide.BooleanOrders.bothAt
#check Singular.Wide.BooleanOrders.witness
#print axioms Singular.Wide.BooleanOrders.witness
#check Singular.Wide.BooleanOrders.uniform
#print axioms Singular.Wide.BooleanOrders.uniform
#check Singular.Wide.First.boundEval
#print axioms Singular.Wide.First.boundEval
#check Singular.Wide.First.noBound
#print axioms Singular.Wide.First.noBound
#check Singular.Wide.First.specializes
#print axioms Singular.Wide.First.specializes
#check Singular.Wide.First.consequences
#print axioms Singular.Wide.First.consequences
#check Singular.Wide.First.pullLimit
#print axioms Singular.Wide.First.pullLimit
#check Singular.Wide.First.injectName
#print axioms Singular.Wide.First.injectName
#check Singular.Wide.First.groundCeiling
#print axioms Singular.Wide.First.groundCeiling
#check Singular.Wide.First.bag
#print axioms Singular.Wide.First.bag
#check Singular.Wide.First.escape
#print axioms Singular.Wide.First.escape
#check Singular.Wide.First.selected
#print axioms Singular.Wide.First.selected
#check Singular.Wide.First.answer
#print axioms Singular.Wide.First.answer
#check Singular.Wide.First.force
#print axioms Singular.Wide.First.force
#check Singular.Wide.First.totalize
#print axioms Singular.Wide.First.totalize
#check Singular.Wide.First.noOnto
#print axioms Singular.Wide.First.noOnto
#check Singular.Wide.First.ontoOfInj
#print axioms Singular.Wide.First.ontoOfInj
#check Singular.Wide.First.high
#print axioms Singular.Wide.First.high
#check Singular.Wide.First.above
#print axioms Singular.Wide.First.above
#check Singular.Wide.First.below
#print axioms Singular.Wide.First.below
#check Singular.Wide.First.identify
#print axioms Singular.Wide.First.identify
#check Singular.Wide.First.firstEq
#print axioms Singular.Wide.First.firstEq
#check Singular.Wide.First.closedEq
#print axioms Singular.Wide.First.closedEq
#check Singular.Wide.First.extendOnto
#print axioms Singular.Wide.First.extendOnto
#check Singular.Wide.First.listChoice
#print axioms Singular.Wide.First.listChoice
#check Singular.Wide.First.extract
#print axioms Singular.Wide.First.extract
#check Singular.Wide.First.firstLimit
#print axioms Singular.Wide.First.firstLimit
#check Singular.Wide.First.descend
#print axioms Singular.Wide.First.descend
#check Singular.Wide.First.finish
#print axioms Singular.Wide.First.finish
#check Singular.Wide.First.finiteGap
#print axioms Singular.Wide.First.finiteGap
#check Singular.Wide.First.fixedLimit
#print axioms Singular.Wide.First.fixedLimit
#check Singular.Wide.First.fixedCof
#print axioms Singular.Wide.First.fixedCof
#check Singular.Wide.First.over
#print axioms Singular.Wide.First.over
#check Singular.Wide.First.initial
#print axioms Singular.Wide.First.initial
#check Singular.Wide.First.fixed
#print axioms Singular.Wide.First.fixed
#print Singular.Wide.BooleanOrders.body
#print Singular.Wide.BooleanOrders.formula
#print Singular.Wide.BooleanOrders.BothAt
#print Singular.Wide.BooleanOrders.Witness
#print Singular.Wide.BooleanOrders.Available
#print Singular.Wide.First.psi
#print Singular.Wide.First.bounded
#print Singular.Wide.First.guard
#print Singular.Wide.First.Holds
#print Singular.Wide.First.Ceiling
#print Singular.Wide.First.FirstLimit
#print Singular.Wide.First.High
#print Singular.Wide.First.boundedValue
#print Singular.Wide.First.limitValue
#print Singular.Wide.First.firstValue
#print Singular.Wide.First.firstF
#print Singular.Wide.First.closed
#print Singular.Wide.First.Final
#print Singular.Wide.First.Initial
#print Singular.Wide.First.Over
#check Singular.LocalGround.ofL
#print axioms Singular.LocalGround.ofL
#check Singular.LocalGround.ofPower
#print axioms Singular.LocalGround.ofPower
#check Singular.LocalGround.below
#print axioms Singular.LocalGround.below
#check Singular.LocalGround.power
#print axioms Singular.LocalGround.power
#check Singular.Wide.Param.parameterizedLocal
#print axioms Singular.Wide.Param.parameterizedLocal
#check Singular.Wide.BooleanOrders.uniformLocal
#print axioms Singular.Wide.BooleanOrders.uniformLocal
#check Singular.Wide.powersetGround
#print axioms Singular.Wide.powersetGround
#check Singular.Wide.localExtension
#print axioms Singular.Wide.localExtension
#check Singular.Wide.First.nextStep
#print axioms Singular.Wide.First.nextStep
#check Singular.Wide.First.stepLt
#print axioms Singular.Wide.First.stepLt
#check Singular.Wide.First.baseLt
#print axioms Singular.Wide.First.baseLt
#check Singular.Wide.First.bandCof
#print axioms Singular.Wide.First.bandCof
#check Singular.Wide.First.bandSing
#print axioms Singular.Wide.First.bandSing
#check Singular.Wide.First.reaches
#print axioms Singular.Wide.First.reaches
#check Singular.Wide.First.manyRegular
#print axioms Singular.Wide.First.manyRegular
#check Singular.Wide.First.noCeiling
#print axioms Singular.Wide.First.noCeiling
#check Singular.Wide.First.lowerBand
#print axioms Singular.Wide.First.lowerBand
#check Singular.Wide.First.coordinate
#print axioms Singular.Wide.First.coordinate
#check Singular.Wide.First.height
#print axioms Singular.Wide.First.height
#check Singular.Wide.First.restricted
#print axioms Singular.Wide.First.restricted
#check Singular.Wide.First.smallGround
#print axioms Singular.Wide.First.smallGround
#check Singular.Wide.Prepare.markSingle
#print axioms Singular.Wide.Prepare.markSingle
#check Singular.Wide.Prepare.names
#print axioms Singular.Wide.Prepare.names
#check Singular.Wide.Prepare.bound
#print axioms Singular.Wide.Prepare.bound
#check Singular.Wide.Prepare.through
#print axioms Singular.Wide.Prepare.through
#check Singular.Wide.Prepare.mix
#print axioms Singular.Wide.Prepare.mix
#check Singular.Wide.Prepare.covers
#print axioms Singular.Wide.Prepare.covers
#check Singular.Wide.Prepare.refineOne
#print axioms Singular.Wide.Prepare.refineOne
#check Singular.Wide.Prepare.refineAll
#print axioms Singular.Wide.Prepare.refineAll
#check Singular.Wide.Prepare.transfer
#print axioms Singular.Wide.Prepare.transfer
#check Singular.Wide.Prepare.short
#print axioms Singular.Wide.Prepare.short
#check Singular.Wide.Prepare.append
#print axioms Singular.Wide.Prepare.append
#check Singular.Wide.Prepare.atGeneric
#print axioms Singular.Wide.Prepare.atGeneric
#check Singular.Wide.Prepare.collapse
#print axioms Singular.Wide.Prepare.collapse
#check Singular.Wide.Prepare.encodeInj
#print axioms Singular.Wide.Prepare.encodeInj
#check Singular.Wide.Prepare.size
#print axioms Singular.Wide.Prepare.size
#check Singular.Wide.Prepare.combine
#print axioms Singular.Wide.Prepare.combine
#check Singular.Wide.Prepare.reflect
#print axioms Singular.Wide.Prepare.reflect
#check Singular.Wide.Prepare.oldOnto
#print axioms Singular.Wide.Prepare.oldOnto
#check Singular.Wide.Prepare.shrink
#print axioms Singular.Wide.Prepare.shrink
#check Singular.Wide.Prepare.decideNext
#print axioms Singular.Wide.Prepare.decideNext
#check Singular.Wide.Prepare.composePossible
#print axioms Singular.Wide.Prepare.composePossible
#check Singular.Wide.Prepare.shorten
#print axioms Singular.Wide.Prepare.shorten
#check Singular.Wide.Prepare.fragments
#print axioms Singular.Wide.Prepare.fragments
#check Singular.Wide.Prepare.regularIn
#print axioms Singular.Wide.Prepare.regularIn
#check Singular.Wide.Prepare.full
#print axioms Singular.Wide.Prepare.full
#check Singular.Wide.Prepare.Next.regular
#print axioms Singular.Wide.Prepare.Next.regular
#check Singular.Wide.Prepare.omegaRegular
#print axioms Singular.Wide.Prepare.omegaRegular
#check Singular.Wide.Prepare.Rungs.info
#print axioms Singular.Wide.Prepare.Rungs.info
#check Singular.Wide.Prepare.initial
#print axioms Singular.Wide.Prepare.initial
#check Singular.Wide.Prepare.Rungs.restrict
#print axioms Singular.Wide.Prepare.Rungs.restrict
#check Singular.Wide.Prepare.Rungs.after
#print axioms Singular.Wide.Prepare.Rungs.after
#check Singular.Wide.Prepare.cmpEval
#print axioms Singular.Wide.Prepare.cmpEval
#check Singular.Wide.Prepare.nextEval
#print axioms Singular.Wide.Prepare.nextEval
#check Singular.Wide.Prepare.Next.truth
#print axioms Singular.Wide.Prepare.Next.truth
#check Singular.Wide.Prepare.Rungs.truth
#print axioms Singular.Wide.Prepare.Rungs.truth
#check Singular.Wide.Prepare.level
#print axioms Singular.Wide.Prepare.level
#check Singular.Wide.Prepare.groundPossible
#print axioms Singular.Wide.Prepare.groundPossible
#check Singular.Wide.Prepare.precise
#print axioms Singular.Wide.Prepare.precise
#check Singular.Wide.Prepare.Rungs.limit
#print axioms Singular.Wide.Prepare.Rungs.limit
#check Singular.Wide.Prepare.bandLimit
#print axioms Singular.Wide.Prepare.bandLimit
#check Singular.Wide.Prepare.atBand
#print axioms Singular.Wide.Prepare.atBand
#check Singular.Wide.Prepare.commute
#print axioms Singular.Wide.Prepare.commute
#check Singular.Wide.Prepare.descSurj
#print axioms Singular.Wide.Prepare.descSurj
#check Singular.Wide.Prepare.descExact
#print axioms Singular.Wide.Prepare.descExact
#check Singular.Wide.Prepare.hasValue
#print axioms Singular.Wide.Prepare.hasValue
#check Singular.Wide.Prepare.values
#print axioms Singular.Wide.Prepare.values
#check Singular.Wide.Prepare.Calculus.compose
#print axioms Singular.Wide.Prepare.Calculus.compose
#check Singular.Wide.Prepare.quotient
#print axioms Singular.Wide.Prepare.quotient
#check Singular.Wide.Prepare.tailOf
#print axioms Singular.Wide.Prepare.tailOf
#check Singular.Wide.Prepare.rungsBase
#print axioms Singular.Wide.Prepare.rungsBase
#check Singular.Wide.Prepare.rungsUp
#print axioms Singular.Wide.Prepare.rungsUp
#check Singular.Wide.Prepare.prepare
#print axioms Singular.Wide.Prepare.prepare
#check Singular.Wide.Prepare.throughoutOf
#print axioms Singular.Wide.Prepare.throughoutOf
#check Singular.Wide.Prepare.composite
#print axioms Singular.Wide.Prepare.composite
#check Singular.Wide.Prepare.closeUp
#print axioms Singular.Wide.Prepare.closeUp
#check Singular.Wide.Prepare.realize
#print axioms Singular.Wide.Prepare.realize
#check Singular.Wide.Prepare.setGeneric
#print axioms Singular.Wide.Prepare.setGeneric
#check Singular.Wide.Prepare.genericGrounds
#print axioms Singular.Wide.Prepare.genericGrounds
#check Singular.Obstructions.wideCover
#print axioms Singular.Obstructions.wideCover
#check Singular.Obstructions.noParameter
#print axioms Singular.Obstructions.noParameter
#check Singular.Obstructions.noFirst
#print axioms Singular.Obstructions.noFirst
#check Singular.Obstructions.blocked
#print axioms Singular.Obstructions.blocked
#check Singular.Wide.Blocks.height
#print axioms Singular.Wide.Blocks.height
#check Singular.Wide.Blocks.singular
#print axioms Singular.Wide.Blocks.singular
#check Singular.Wide.Blocks.count
#print axioms Singular.Wide.Blocks.count
#check Singular.Wide.Blocks.increases
#print axioms Singular.Wide.Blocks.increases
#check Singular.Wide.Blocks.same
#print axioms Singular.Wide.Blocks.same
#check Singular.Wide.Blocks.fail
#print axioms Singular.Wide.Blocks.fail
#check Singular.Wide.Blocks.specializes
#print axioms Singular.Wide.Blocks.specializes
#check Singular.Wide.Blocks.consequences
#print axioms Singular.Wide.Blocks.consequences
#check Singular.Wide.Blocks.finiteGap
#print axioms Singular.Wide.Blocks.finiteGap
#check Singular.Wide.Blocks.small
#print axioms Singular.Wide.Blocks.small
#check Singular.Wide.Blocks.gather
#print axioms Singular.Wide.Blocks.gather
#check Singular.Wide.Blocks.bag
#print axioms Singular.Wide.Blocks.bag
#check Singular.Wide.Blocks.answer
#print axioms Singular.Wide.Blocks.answer
#check Singular.Wide.Blocks.force
#print axioms Singular.Wide.Blocks.force
#check Singular.Wide.Blocks.minimal
#print axioms Singular.Wide.Blocks.minimal
#check Singular.Wide.Blocks.high
#print axioms Singular.Wide.Blocks.high
#check Singular.Wide.Blocks.atTop
#print axioms Singular.Wide.Blocks.atTop
#check Singular.Wide.Blocks.unique
#print axioms Singular.Wide.Blocks.unique
#check Singular.Wide.Blocks.tallEq
#print axioms Singular.Wide.Blocks.tallEq
#check Singular.Wide.Blocks.leastEq
#print axioms Singular.Wide.Blocks.leastEq
#check Singular.Wide.Blocks.closedEq
#print axioms Singular.Wide.Blocks.closedEq
#check Singular.Wide.Blocks.concrete
#print axioms Singular.Wide.Blocks.concrete
#check Singular.Wide.Blocks.finiteMultiples
#print axioms Singular.Wide.Blocks.finiteMultiples
#print Singular.LocalGround
#print Singular.Wide.First.band
#print Singular.Wide.First.step
#print Singular.Wide.First.inclusion
#print Singular.Wide.Prepare.Term
#print Singular.Wide.Prepare.Extends
#print Singular.Wide.Prepare.Cond
#print Singular.Wide.Prepare.proj
#print Singular.Wide.Prepare.generic
#print Singular.Wide.Prepare.Next
#print Singular.Wide.Prepare.RegularAt
#print Singular.Wide.Prepare.Rungs
#print Singular.Wide.Prepare.cmpF
#print Singular.Wide.Prepare.next
#print Singular.Wide.Prepare.levelF
#print Singular.Wide.Prepare.Level
#print Singular.Wide.Prepare.stretch
#print Singular.Wide.Prepare.joinProj
#print Singular.Wide.Prepare.Calculus
#print Singular.Wide.Prepare.Values
#print Singular.Wide.Prepare.DenseQuotient
#print Singular.Wide.Prepare.Tail
#print Singular.Wide.Prepare.Prepared
#print Singular.Wide.Prepare.Throughout
#print Singular.Wide.Prepare.Composite
#print Singular.Wide.Prepare.FinalStage
#print Singular.Wide.Prepare.Extension
#print Singular.Wide.Blocks.index
#print Singular.Wide.Blocks.apex
#print Singular.Wide.Blocks.low
#print Singular.Wide.Blocks.sentence
#print Singular.Wide.Blocks.Holds
#print Singular.Wide.Blocks.Good
#print Singular.Wide.Blocks.tall
#print Singular.Wide.Blocks.least
#print Singular.Wide.Blocks.tallF
#print Singular.Wide.Blocks.leastF
#print Singular.Wide.Blocks.closed
#print Singular.Wide.Blocks.Forced
#check Singular.Signal.localBound
#print axioms Singular.Signal.localBound
#check Singular.Signal.bounded
#print axioms Singular.Signal.bounded
#check Singular.Signal.matchNode
#print axioms Singular.Signal.matchNode
#check Singular.Signal.below
#print axioms Singular.Signal.below
#check Singular.Signal.differentDown
#print axioms Singular.Signal.differentDown
#check Singular.Signal.excludeStep
#print axioms Singular.Signal.excludeStep
#check Singular.Signal.listed
#print axioms Singular.Signal.listed
#check Singular.Signal.Board.Ext.read
#print axioms Singular.Signal.Board.Ext.read
#check Singular.Signal.Board.Ext.trans
#print axioms Singular.Signal.Board.Ext.trans
#check Singular.Signal.Board.assemble
#print axioms Singular.Signal.Board.assemble
#check Singular.Signal.Board.add
#print axioms Singular.Signal.Board.add
#check Singular.Signal.Board.belowCeiling
#print axioms Singular.Signal.Board.belowCeiling
#check Singular.Signal.Board.fresh
#print axioms Singular.Signal.Board.fresh
#check Singular.Signal.Board.extend
#print axioms Singular.Signal.Board.extend
#check Singular.Signal.Board.joint
#print axioms Singular.Signal.Board.joint
#check Singular.Signal.Board.combine
#print axioms Singular.Signal.Board.combine
#check Singular.Signal.Board.closed
#print axioms Singular.Signal.Board.closed
#check Singular.Signal.Board.here
#print axioms Singular.Signal.Board.here
#check Singular.Signal.Board.read
#print axioms Singular.Signal.Board.read
#check Singular.Signal.Board.enter
#print axioms Singular.Signal.Board.enter
#check Singular.Signal.Board.unique
#print axioms Singular.Signal.Board.unique
#check Singular.Signal.Board.total
#print axioms Singular.Signal.Board.total
#check Singular.Signal.Board.consistent
#print axioms Singular.Signal.Board.consistent
#check Singular.Signal.Board.separate
#print axioms Singular.Signal.Board.separate
#check Singular.Signal.Board.allListed
#print axioms Singular.Signal.Board.allListed
#check Singular.Signal.window
#print axioms Singular.Signal.window
#check Singular.Signal.countLower
#print axioms Singular.Signal.countLower
#check Singular.Signal.directedLower
#print axioms Singular.Signal.directedLower
#check Singular.Signal.keepLower
#print axioms Singular.Signal.keepLower
#check Singular.Signal.moveCoherent
#print axioms Singular.Signal.moveCoherent
#check Singular.Signal.preserve
#print axioms Singular.Signal.preserve
#check Singular.Signal.Board.compatible
#print axioms Singular.Signal.Board.compatible
#check Singular.Signal.Board.times
#print axioms Singular.Signal.Board.times
#check Singular.Signal.Board.few
#print axioms Singular.Signal.Board.few
#check Singular.Signal.Board.smallAlmost
#print axioms Singular.Signal.Board.smallAlmost
#check Singular.Signal.Board.capCH
#print axioms Singular.Signal.Board.capCH
#check Singular.Signal.Board.rowBound
#print axioms Singular.Signal.Board.rowBound
#check Singular.Signal.Board.tracks
#print axioms Singular.Signal.Board.tracks
#check Singular.Signal.Board.patterns
#print axioms Singular.Signal.Board.patterns
#check Singular.Signal.Board.fromCode
#print axioms Singular.Signal.Board.fromCode
#check Singular.Signal.Board.knaster
#print axioms Singular.Signal.Board.knaster
#check Singular.Signal.Board.recover
#print axioms Singular.Signal.Board.recover
#check Singular.Signal.Board.size
#print axioms Singular.Signal.Board.size
#check Singular.Signal.Board.over
#print axioms Singular.Signal.Board.over
#check Singular.Signal.Board.onto
#print axioms Singular.Signal.Board.onto
#check Singular.Signal.Board.present
#print axioms Singular.Signal.Board.present
#check Singular.Signal.Board.levelRead
#print axioms Singular.Signal.Board.levelRead
#check Singular.Signal.Board.eventually
#print axioms Singular.Signal.Board.eventually
#check Singular.Signal.through
#print axioms Singular.Signal.through
#check Singular.Signal.named
#print axioms Singular.Signal.named
#check Singular.Signal.moveTotal
#print axioms Singular.Signal.moveTotal
#check Singular.Signal.equalPath
#print axioms Singular.Signal.equalPath
#check Singular.Signal.identifiedUnique
#print axioms Singular.Signal.identifiedUnique
#check Singular.Signal.reading
#print axioms Singular.Signal.reading
#check Singular.Signal.addresses
#print axioms Singular.Signal.addresses
#check Singular.Signal.exactAfter
#print axioms Singular.Signal.exactAfter
#check Singular.Signal.result
#print axioms Singular.Signal.result
#print Singular.Signal.Coherent
#print Singular.Signal.Through
#print Singular.Signal.Different
#print Singular.Signal.Agrees
#print Singular.Signal.Fusion
#print Singular.Signal.Board
#print Singular.Signal.Board.atRow
#print Singular.Signal.Board.Ext
#print Singular.Signal.Board.start
#print Singular.Signal.Board.head
#print Singular.Signal.Board.ceiling
#print Singular.Signal.Board.names
#print Singular.Signal.Board.fusion
#print Singular.Signal.moved
#print Singular.Signal.transport
#print Singular.Signal.Board.walk
#print Singular.Signal.Board.chart
#print Singular.Signal.Board.code
#print Singular.Signal.Board.list
#print Singular.Signal.Board.mark
#print Singular.Signal.edge
#print Singular.Signal.Branch
#print Singular.Signal.Total
#print Singular.Signal.Single
#print Singular.Signal.branchName
#print Singular.Signal.Identifies
#print Singular.Signal.From
#print Singular.Signal.Eventually
#print Singular.Signal.key
#print Singular.Signal.Exact
#print Singular.Signal.Matrix
#print Singular.Signal.Path
#print Singular.Signal.Data
#print Singular.Signal.Addresses
#check Singular.Signal.Stage.arith
#print axioms Singular.Signal.Stage.arith
#check Singular.Signal.Stage.regular
#print axioms Singular.Signal.Stage.regular
#check Singular.Signal.Stage.many
#print axioms Singular.Signal.Stage.many
#check Singular.Signal.Stage.small
#print axioms Singular.Signal.Stage.small
#check Singular.Signal.Stage.atBoard
#print axioms Singular.Signal.Stage.atBoard
#check Singular.Signal.Stage.aboveBoard
#print axioms Singular.Signal.Stage.aboveBoard
#check Singular.Signal.Stage.finiteSize
#print axioms Singular.Signal.Stage.finiteSize
#check Singular.Signal.Stage.baseSize
#print axioms Singular.Signal.Stage.baseSize
#check Singular.Signal.Stage.ccAfter
#print axioms Singular.Signal.Stage.ccAfter
#check Singular.Signal.Stage.quotient
#print axioms Singular.Signal.Stage.quotient
#check Singular.Signal.Stage.cap
#print axioms Singular.Signal.Stage.cap
#check Singular.Signal.Stage.schedule
#print axioms Singular.Signal.Stage.schedule
#check Singular.Signal.Stage.pathDown
#print axioms Singular.Signal.Stage.pathDown
#check Singular.Signal.Stage.surjective
#print axioms Singular.Signal.Stage.surjective
#check Singular.Signal.Stage.testDown
#print axioms Singular.Signal.Stage.testDown
#check Singular.Signal.Stage.entriesDown
#print axioms Singular.Signal.Stage.entriesDown
#check Singular.Signal.Stage.allRegular
#print axioms Singular.Signal.Stage.allRegular
#check Singular.Signal.Stage.safe
#print axioms Singular.Signal.Stage.safe
#check Singular.Signal.Stage.denseOrder
#print axioms Singular.Signal.Stage.denseOrder
#check Singular.Signal.Stage.readPath
#print axioms Singular.Signal.Stage.readPath
#check Singular.Signal.Stage.readBelow
#print axioms Singular.Signal.Stage.readBelow
#check Singular.Signal.Prescription.second
#print axioms Singular.Signal.Prescription.second
#check Singular.Signal.Prescription.vertices
#print axioms Singular.Signal.Prescription.vertices
#check Singular.Signal.Prescription.collect
#print axioms Singular.Signal.Prescription.collect
#check Singular.Signal.Prescription.pools
#print axioms Singular.Signal.Prescription.pools
#check Singular.Signal.Prescription.agreeTest
#print axioms Singular.Signal.Prescription.agreeTest
#check Singular.Signal.Prescription.agreeLabels
#print axioms Singular.Signal.Prescription.agreeLabels
#check Singular.Signal.Prescription.requested
#print axioms Singular.Signal.Prescription.requested
#check Continuum.Preparation.Batch.Arrays.AtFirst.exclude
#print axioms Continuum.Preparation.Batch.Arrays.AtFirst.exclude
#check Singular.Signal.Prescription.onto
#print axioms Singular.Signal.Prescription.onto
#check Singular.Signal.Prescription.closedRank
#print axioms Singular.Signal.Prescription.closedRank
#check Singular.Signal.Prescription.over
#print axioms Singular.Signal.Prescription.over
#check Singular.Signal.Prescription.pair
#print axioms Singular.Signal.Prescription.pair
#check Singular.Signal.Prescription.layerSize
#print axioms Singular.Signal.Prescription.layerSize
#check Singular.Signal.Prescription.enough
#print axioms Singular.Signal.Prescription.enough
#check Singular.Signal.Prescription.fixes
#print axioms Singular.Signal.Prescription.fixes
#check Singular.Signal.Prescription.correct
#print axioms Singular.Signal.Prescription.correct
#check Singular.Signal.Prescription.node_unique
#print axioms Singular.Signal.Prescription.node_unique
#check Singular.Signal.Prescription.tuple_unique
#print axioms Singular.Signal.Prescription.tuple_unique
#check Singular.Signal.Prescription.literal
#print axioms Singular.Signal.Prescription.literal
#check Singular.Signal.Prescription.atHeight
#print axioms Singular.Signal.Prescription.atHeight
#check Singular.Signal.Prescription.read
#print axioms Singular.Signal.Prescription.read
#check Singular.Signal.Prescription.finalKey
#print axioms Singular.Signal.Prescription.finalKey
#check Singular.Signal.Stage.assemble
#print axioms Singular.Signal.Stage.assemble
#check Singular.Signal.Stage.stage
#print axioms Singular.Signal.Stage.stage
#check Singular.Signal.Stage.separated
#print axioms Singular.Signal.Stage.separated
#check Singular.Signal.Stage.powers
#print axioms Singular.Signal.Stage.powers
#check Singular.Signal.Stage.actual
#print axioms Singular.Signal.Stage.actual
#print Singular.Signal.Stage.Origin
#print Singular.Signal.Stage.Forest
#print Singular.Signal.Stage.image
#print Singular.Signal.Stage.lowerPath
#print Singular.Signal.Stage.upperPath
#print Singular.Signal.Prescription.Layer
#print Singular.Signal.Prescription.back
#print Singular.Signal.Prescription.Place
#print Singular.Signal.Prescription.Site
#print Singular.Signal.Prescription.pairAt
#print Singular.Signal.Prescription.lift
#print Singular.Signal.Prescription.num
#print Singular.Signal.Prescription.node
#print Singular.Signal.Prescription.tuple
#print Singular.Signal.Prescription.site
#print Singular.Signal.Prescription.location
#print Singular.Signal.Prescription.label
#print Singular.Signal.Prescription.rows
#print Singular.Signal.Prescription.setup
#print Singular.Signal.Stage.Finish
#print Singular.Signal.Stage.Family
#print Singular.Signal.Stage.realProjection
#print Singular.Signal.Stage.reduce
#print Singular.Signal.Stage.Positions
#print Singular.Signal.Stage.Source
#print Singular.Signal.Stage.initial
#print Singular.Signal.Stage.Listed
#print Singular.Signal.Stage.see
#print Singular.Signal.Stage.TrueHeight
#check Singular.Signal.Diagram.MatchAt.identity
#print axioms Singular.Signal.Diagram.MatchAt.identity
#check Singular.Signal.Diagram.MatchAt.rigid
#print axioms Singular.Signal.Diagram.MatchAt.rigid
#check Singular.Signal.Diagram.earlier
#print axioms Singular.Signal.Diagram.earlier
#check Singular.Signal.Diagram.fills
#print axioms Singular.Signal.Diagram.fills
#check Singular.Signal.Diagram.faithful
#print axioms Singular.Signal.Diagram.faithful
#check Singular.Signal.Diagram.width_le
#print axioms Singular.Signal.Diagram.width_le
#check Singular.Signal.Diagram.width_small
#print axioms Singular.Signal.Diagram.width_small
#check Singular.Signal.Diagram.sameOrdinal
#print axioms Singular.Signal.Diagram.sameOrdinal
#check Singular.Signal.Diagram.unmixed
#print axioms Singular.Signal.Diagram.unmixed
#check Singular.Signal.Diagram.width_cases
#print axioms Singular.Signal.Diagram.width_cases
#check Singular.Signal.Diagram.next_iff
#print axioms Singular.Signal.Diagram.next_iff
#check Singular.Signal.Diagram.below
#print axioms Singular.Signal.Diagram.below
#check Singular.Signal.Diagram.exactToken
#print axioms Singular.Signal.Diagram.exactToken
#check Singular.Signal.Diagram.fromToken
#print axioms Singular.Signal.Diagram.fromToken
#check Singular.Signal.Diagram.Means.down
#print axioms Singular.Signal.Diagram.Means.down
#check Singular.Signal.Diagram.path_exact
#print axioms Singular.Signal.Diagram.path_exact
#check Singular.Signal.Diagram.refineAt
#print axioms Singular.Signal.Diagram.refineAt
#check Singular.Signal.Diagram.Read.down
#print axioms Singular.Signal.Diagram.Read.down
#check Singular.Signal.Diagram.read_iff
#print axioms Singular.Signal.Diagram.read_iff
#check Singular.Signal.Diagram.Fits.down
#print axioms Singular.Signal.Diagram.Fits.down
#check Singular.Signal.Diagram.fits_iff
#print axioms Singular.Signal.Diagram.fits_iff
#check Singular.Signal.Diagram.negative_const
#print axioms Singular.Signal.Diagram.negative_const
#check Singular.Signal.Diagram.order_iff
#print axioms Singular.Signal.Diagram.order_iff
#check Singular.Signal.Diagram.compare_iff
#print axioms Singular.Signal.Diagram.compare_iff
#check Singular.Signal.Diagram.Report.sound
#print axioms Singular.Signal.Diagram.Report.sound
#check Singular.Signal.Diagram.proper
#print axioms Singular.Signal.Diagram.proper
#check Singular.Signal.Diagram.Means.of_dense
#print axioms Singular.Signal.Diagram.Means.of_dense
#check Singular.Signal.Diagram.locate
#print axioms Singular.Signal.Diagram.locate
#check Singular.Signal.Diagram.ListAt.all
#print axioms Singular.Signal.Diagram.ListAt.all
#check Singular.Signal.Diagram.ListAt.find
#print axioms Singular.Signal.Diagram.ListAt.find
#check Singular.Signal.Diagram.listedAt
#print axioms Singular.Signal.Diagram.listedAt
#check Singular.Signal.Diagram.complete
#print axioms Singular.Signal.Diagram.complete
#check Singular.Signal.Diagram.node_lt
#print axioms Singular.Signal.Diagram.node_lt
#check Singular.Signal.Diagram.number_unique
#print axioms Singular.Signal.Diagram.number_unique
#check Singular.Signal.Diagram.more_at
#print axioms Singular.Signal.Diagram.more_at
#check Singular.Signal.Diagram.decode_at
#print axioms Singular.Signal.Diagram.decode_at
#check Singular.Signal.Diagram.lifted_at
#print axioms Singular.Signal.Diagram.lifted_at
#check Singular.Signal.Diagram.recover
#print axioms Singular.Signal.Diagram.recover
#check Singular.Signal.Diagram.paths_same
#print axioms Singular.Signal.Diagram.paths_same
#check Singular.Signal.Diagram.side_iff
#print axioms Singular.Signal.Diagram.side_iff
#check Singular.Signal.Diagram.eq_of_sides
#print axioms Singular.Signal.Diagram.eq_of_sides
#check Singular.Signal.Diagram.side_congr
#print axioms Singular.Signal.Diagram.side_congr
#check Singular.Signal.Diagram.Accepts.sound
#print axioms Singular.Signal.Diagram.Accepts.sound
#check Singular.Signal.Diagram.genuine
#print axioms Singular.Signal.Diagram.genuine
#check Singular.Signal.Diagram.graph_iff
#print axioms Singular.Signal.Diagram.graph_iff
#check Singular.Signal.Diagram.newReals
#print axioms Singular.Signal.Diagram.newReals
#check Singular.Signal.Diagram.full
#print axioms Singular.Signal.Diagram.full
#check Singular.Signal.Diagram.result
#print axioms Singular.Signal.Diagram.result
#check Singular.Signal.Address.variable_has
#print axioms Singular.Signal.Address.variable_has
#check Singular.Signal.Address.Has.pair
#print axioms Singular.Signal.Address.Has.pair
#check Singular.Signal.Address.Has.triple
#print axioms Singular.Signal.Address.Has.triple
#check Singular.Signal.Address.Has.sign
#print axioms Singular.Signal.Address.Has.sign
#check Singular.Signal.Address.large
#print axioms Singular.Signal.Address.large
#check Singular.Signal.Address.raise
#print axioms Singular.Signal.Address.raise
#check Singular.Signal.Address.tested
#print axioms Singular.Signal.Address.tested
#check Singular.Signal.Address.id_lift
#print axioms Singular.Signal.Address.id_lift
#check Singular.Signal.Address.twice_lift
#print axioms Singular.Signal.Address.twice_lift
#check Singular.Signal.Address.triple_lift
#print axioms Singular.Signal.Address.triple_lift
#check Singular.Signal.Address.cast_double
#print axioms Singular.Signal.Address.cast_double
#check Singular.Signal.Address.cast_three
#print axioms Singular.Signal.Address.cast_three
#check Singular.Signal.Address.height_at
#print axioms Singular.Signal.Address.height_at
#check Singular.Signal.Address.number_at
#print axioms Singular.Signal.Address.number_at
#check Singular.Signal.Address.On.pair
#print axioms Singular.Signal.Address.On.pair
#check Singular.Signal.Address.On.triple
#print axioms Singular.Signal.Address.On.triple
#check Singular.Signal.Address.On.test
#print axioms Singular.Signal.Address.On.test
#check Singular.Signal.Address.edge_value
#print axioms Singular.Signal.Address.edge_value
#check Singular.Signal.Address.mark_value
#print axioms Singular.Signal.Address.mark_value
#check Singular.Signal.Literal.big
#print axioms Singular.Signal.Literal.big
#check Singular.Signal.Literal.enough
#print axioms Singular.Signal.Literal.enough
#check Singular.Signal.Literal.test_eq
#print axioms Singular.Signal.Literal.test_eq
#check Singular.Signal.Literal.and_eq
#print axioms Singular.Signal.Literal.and_eq
#check Singular.Signal.Literal.imp_eq
#print axioms Singular.Signal.Literal.imp_eq
#check Singular.Signal.Literal.ex_eq
#print axioms Singular.Signal.Literal.ex_eq
#check Singular.Signal.Literal.Runs.family
#print axioms Singular.Signal.Literal.Runs.family
#check Singular.Signal.Literal.Runs.all
#print axioms Singular.Signal.Literal.Runs.all
#check Singular.Signal.Literal.Runs.some
#print axioms Singular.Signal.Literal.Runs.some
#check Singular.Signal.Literal.ranks
#print axioms Singular.Signal.Literal.ranks
#check Singular.Signal.Literal.nats
#print axioms Singular.Signal.Literal.nats
#check Singular.Signal.Literal.initial
#print axioms Singular.Signal.Literal.initial
#check Singular.Signal.Literal.signed_truth
#print axioms Singular.Signal.Literal.signed_truth
#check Singular.Signal.Literal.member_sign
#print axioms Singular.Signal.Literal.member_sign
#check Singular.Signal.Literal.entry_eq
#print axioms Singular.Signal.Literal.entry_eq
#check Singular.Signal.Literal.entry_at
#print axioms Singular.Signal.Literal.entry_at
#check Singular.Signal.Literal.number_ok
#print axioms Singular.Signal.Literal.number_ok
#check Singular.Signal.Literal.fixed_value
#print axioms Singular.Signal.Literal.fixed_value
#check Singular.Signal.Literal.edge_eq
#print axioms Singular.Signal.Literal.edge_eq
#check Singular.Signal.Literal.zero
#print axioms Singular.Signal.Literal.zero
#check Singular.Signal.Literal.one
#print axioms Singular.Signal.Literal.one
#check Singular.Signal.Literal.addLevels
#print axioms Singular.Signal.Literal.addLevels
#check Singular.Signal.Literal.forces_all
#print axioms Singular.Signal.Literal.forces_all
#check Singular.Signal.Literal.forces_some
#print axioms Singular.Signal.Literal.forces_some
#check Singular.Signal.Literal.two_imp
#print axioms Singular.Signal.Literal.two_imp
#check Singular.Signal.Literal.four_imp
#print axioms Singular.Signal.Literal.four_imp
#check Singular.Signal.Literal.guarded
#print axioms Singular.Signal.Literal.guarded
#check Singular.Signal.Literal.le_test
#print axioms Singular.Signal.Literal.le_test
#check Singular.Signal.Literal.natural_test
#print axioms Singular.Signal.Literal.natural_test
#check Singular.Signal.Literal.total_iff
#print axioms Singular.Signal.Literal.total_iff
#check Singular.Signal.Literal.together_iff
#print axioms Singular.Signal.Literal.together_iff
#check Singular.Signal.Literal.pairs_iff
#print axioms Singular.Signal.Literal.pairs_iff
#check Singular.Signal.Literal.branch_iff
#print axioms Singular.Signal.Literal.branch_iff
#check Singular.Signal.Literal.or_eq
#print axioms Singular.Signal.Literal.or_eq
#check Singular.Signal.Literal.onLevel_iff
#print axioms Singular.Signal.Literal.onLevel_iff
#check Singular.Signal.Literal.allNodes_iff
#print axioms Singular.Signal.Literal.allNodes_iff
#check Singular.Signal.Literal.after_iff
#print axioms Singular.Signal.Literal.after_iff
#check Singular.Signal.Literal.eventual_iff
#print axioms Singular.Signal.Literal.eventual_iff
#check Singular.Signal.Literal.starts
#print axioms Singular.Signal.Literal.starts
#check Singular.Signal.Literal.level_mem
#print axioms Singular.Signal.Literal.level_mem
#check Singular.Signal.Literal.eq_test
#print axioms Singular.Signal.Literal.eq_test
#check Singular.Signal.Literal.or_test
#print axioms Singular.Signal.Literal.or_test
#check Singular.Signal.Literal.Params.up
#print axioms Singular.Signal.Literal.Params.up
#check Singular.Signal.Literal.initial_iff
#print axioms Singular.Signal.Literal.initial_iff
#check Singular.Signal.Literal.Runs.ball
#print axioms Singular.Signal.Literal.Runs.ball
#check Singular.Signal.Literal.gap_iff
#print axioms Singular.Signal.Literal.gap_iff
#check Singular.Signal.Literal.next_value
#print axioms Singular.Signal.Literal.next_value
#check Singular.Signal.Literal.empty_iff
#print axioms Singular.Signal.Literal.empty_iff
#check Singular.Signal.Literal.read_value
#print axioms Singular.Signal.Literal.read_value
#check Singular.Signal.Literal.witness_iff
#print axioms Singular.Signal.Literal.witness_iff
#check Singular.Signal.Literal.left_at
#print axioms Singular.Signal.Literal.left_at
#check Singular.Signal.Literal.right_at
#print axioms Singular.Signal.Literal.right_at
#check Singular.Signal.Literal.fit_eq
#print axioms Singular.Signal.Literal.fit_eq
#check Singular.Signal.Literal.row_iff
#print axioms Singular.Signal.Literal.row_iff
#check Singular.Signal.Literal.column_iff
#print axioms Singular.Signal.Literal.column_iff
#check Singular.Signal.Literal.total_present
#print axioms Singular.Signal.Literal.total_present
#check Singular.Signal.Literal.choose_iff
#print axioms Singular.Signal.Literal.choose_iff
#check Singular.Signal.Literal.compare_value
#print axioms Singular.Signal.Literal.compare_value
#check Singular.Signal.Literal.order_all
#print axioms Singular.Signal.Literal.order_all
#check Singular.Signal.Literal.order_iff
#print axioms Singular.Signal.Literal.order_iff
#check Singular.Signal.Literal.report_iff
#print axioms Singular.Signal.Literal.report_iff
#check Singular.Signal.Literal.point_size
#print axioms Singular.Signal.Literal.point_size
#check Singular.Signal.Literal.modest.prod
#print axioms Singular.Signal.Literal.modest.prod
#check Singular.Signal.Literal.modest.write
#print axioms Singular.Signal.Literal.modest.write
#check Singular.Signal.Literal.realize_map
#print axioms Singular.Signal.Literal.realize_map
#check Singular.Signal.Literal.withMap_sound
#print axioms Singular.Signal.Literal.withMap_sound
#check Singular.Signal.Literal.withMap_ok
#print axioms Singular.Signal.Literal.withMap_ok
#check Singular.Signal.Literal.locate_sound
#print axioms Singular.Signal.Literal.locate_sound
#check Singular.Signal.Literal.locate_ok
#print axioms Singular.Signal.Literal.locate_ok
#check Singular.Signal.Literal.rows_size
#print axioms Singular.Signal.Literal.rows_size
#check Singular.Signal.Literal.nat_size
#print axioms Singular.Signal.Literal.nat_size
#check Singular.Signal.Literal.list_bound
#print axioms Singular.Signal.Literal.list_bound
#check Singular.Signal.Literal.display
#print axioms Singular.Signal.Literal.display
#check Singular.Signal.Literal.Displays.meaning
#print axioms Singular.Signal.Literal.Displays.meaning
#check Singular.Signal.Literal.Displays.lower
#print axioms Singular.Signal.Literal.Displays.lower
#check Singular.Signal.Literal.located
#print axioms Singular.Signal.Literal.located
#check Singular.Signal.Literal.lower_sound
#print axioms Singular.Signal.Literal.lower_sound
#check Singular.Signal.Literal.lower_ok
#print axioms Singular.Signal.Literal.lower_ok
#check Singular.Signal.Literal.node_has
#print axioms Singular.Signal.Literal.node_has
#check Singular.Signal.Literal.point_modest
#print axioms Singular.Signal.Literal.point_modest
#check Singular.Signal.Literal.giveNodes
#print axioms Singular.Signal.Literal.giveNodes
#check Singular.Signal.Literal.fromThrough
#print axioms Singular.Signal.Literal.fromThrough
#check Singular.Signal.Literal.path_criterion
#print axioms Singular.Signal.Literal.path_criterion
#check Singular.Signal.Literal.run_point
#print axioms Singular.Signal.Literal.run_point
#check Singular.Signal.Literal.row_levels
#print axioms Singular.Signal.Literal.row_levels
#check Singular.Signal.Literal.requested
#print axioms Singular.Signal.Literal.requested
#check Singular.Signal.Literal.pair_value
#print axioms Singular.Signal.Literal.pair_value
#check Singular.Signal.Literal.edges_iff
#print axioms Singular.Signal.Literal.edges_iff
#check Singular.Signal.Literal.walk_eq
#print axioms Singular.Signal.Literal.walk_eq
#check Singular.Signal.Literal.bit_iff
#print axioms Singular.Signal.Literal.bit_iff
#check Singular.Signal.Literal.output_iff
#print axioms Singular.Signal.Literal.output_iff
#check Singular.Signal.Literal.less
#print axioms Singular.Signal.Literal.less
#check Singular.Signal.Literal.sound
#print axioms Singular.Signal.Literal.sound
#check Singular.Signal.Literal.proper
#print axioms Singular.Signal.Literal.proper
#check Singular.Signal.Literal.graph_exact
#print axioms Singular.Signal.Literal.graph_exact
#check Singular.Signal.Sentence.call_comp
#print axioms Singular.Signal.Sentence.call_comp
#check Singular.Signal.Sentence.task_iff
#print axioms Singular.Signal.Sentence.task_iff
#check Singular.Signal.Sentence.consequence
#print axioms Singular.Signal.Sentence.consequence
#check Singular.Signal.Sentence.plateau
#print axioms Singular.Signal.Sentence.plateau
#check Singular.Signal.Sentence.RightAt.down
#print axioms Singular.Signal.Sentence.RightAt.down
#check Singular.Signal.Sentence.calibrate
#print axioms Singular.Signal.Sentence.calibrate
#check Singular.Signal.Sentence.trial_value
#print axioms Singular.Signal.Sentence.trial_value
#check Singular.Signal.Sentence.read_value
#print axioms Singular.Signal.Sentence.read_value
#check Singular.Signal.Sentence.call_eq
#print axioms Singular.Signal.Sentence.call_eq
#check Singular.Signal.Sentence.exact_graph
#print axioms Singular.Signal.Sentence.exact_graph
#check Singular.Signal.Sentence.check_sound
#print axioms Singular.Signal.Sentence.check_sound
#check Singular.Signal.Sentence.check_dense
#print axioms Singular.Signal.Sentence.check_dense
#check Singular.Signal.Sentence.subset_shift
#print axioms Singular.Signal.Sentence.subset_shift
#check Singular.Signal.Sentence.inspect
#print axioms Singular.Signal.Sentence.inspect
#check Singular.Signal.Sentence.by_cells
#print axioms Singular.Signal.Sentence.by_cells
#check Singular.Signal.Sentence.represent
#print axioms Singular.Signal.Sentence.represent
#check Singular.Signal.Sentence.findOrdinal
#print axioms Singular.Signal.Sentence.findOrdinal
#check Singular.Signal.Sentence.value_eq
#print axioms Singular.Signal.Sentence.value_eq
#check Singular.Signal.Sentence.single
#print axioms Singular.Signal.Sentence.single
#check Singular.Signal.Sentence.denseCheck
#print axioms Singular.Signal.Sentence.denseCheck
#check Singular.Signal.Sentence.cellAgreement
#print axioms Singular.Signal.Sentence.cellAgreement
#check Singular.Signal.Sentence.covered
#print axioms Singular.Signal.Sentence.covered
#check Singular.Signal.Sentence.coversAll
#print axioms Singular.Signal.Sentence.coversAll
#check Singular.Signal.Sentence.hitDense
#print axioms Singular.Signal.Sentence.hitDense
#check Singular.Signal.Sentence.fullDense
#print axioms Singular.Signal.Sentence.fullDense
#check Singular.Signal.Sentence.uniqueAt
#print axioms Singular.Signal.Sentence.uniqueAt
#check Singular.Signal.Sentence.attach
#print axioms Singular.Signal.Sentence.attach
#check Singular.Signal.Sentence.ready
#print axioms Singular.Signal.Sentence.ready
#check Singular.Signal.Sentence.finiteLevels
#print axioms Singular.Signal.Sentence.finiteLevels
#check Singular.Signal.Sentence.good
#print axioms Singular.Signal.Sentence.good
#check Singular.Signal.Sentence.answers
#print axioms Singular.Signal.Sentence.answers
#check Singular.Signal.Sentence.answered
#print axioms Singular.Signal.Sentence.answered
#check Singular.Signal.Sentence.overH
#print axioms Singular.Signal.Sentence.overH
#check Singular.Signal.Sentence.close_eq
#print axioms Singular.Signal.Sentence.close_eq
#check Singular.Signal.Sentence.realize
#print axioms Singular.Signal.Sentence.realize
#check Singular.Signal.Sentence.concrete
#print axioms Singular.Signal.Sentence.concrete
#check Singular.Signal.Sentence.result
#print axioms Singular.Signal.Sentence.result
#print Singular.Signal.Diagram.O
#print Singular.Signal.Diagram.MatchAt
#print Singular.Signal.Diagram.index
#print Singular.Signal.Diagram.width
#print Singular.Signal.Diagram.arrange
#print Singular.Signal.Diagram.position
#print Singular.Signal.Diagram.tag
#print Singular.Signal.Diagram.Present
#print Singular.Signal.Diagram.Sorts
#print Singular.Signal.Diagram.mapping
#print Singular.Signal.Diagram.Next
#print Singular.Signal.Diagram.limit
#print Singular.Signal.Diagram.Token
#print Singular.Signal.Diagram.token
#print Singular.Signal.Diagram.Extra
#print Singular.Signal.Diagram.code
#print Singular.Signal.Diagram.labels
#print Singular.Signal.Diagram.Means
#print Singular.Signal.Diagram.legal
#print Singular.Signal.Diagram.path
#print Singular.Signal.Diagram.Read
#print Singular.Signal.Diagram.Fits
#print Singular.Signal.Diagram.ChecksOrder
#print Singular.Signal.Diagram.Report
#print Singular.Signal.Diagram.Locates
#print Singular.Signal.Diagram.ListAt
#print Singular.Signal.Diagram.Entry
#print Singular.Signal.Diagram.number
#print Singular.Signal.Diagram.place
#print Singular.Signal.Diagram.Trees
#print Singular.Signal.Diagram.cell
#print Singular.Signal.Diagram.onEntry
#print Singular.Signal.Diagram.more
#print Singular.Signal.Diagram.book
#print Singular.Signal.Diagram.decode
#print Singular.Signal.Diagram.lifted
#print Singular.Signal.Diagram.Accepts
#print Singular.Signal.Diagram.Graph
#print Singular.Signal.Diagram.Fresh
#print Singular.Signal.Diagram.FullGraph
#print Singular.Signal.Address.box
#print Singular.Signal.Address.variableAt
#print Singular.Signal.Address.Expr
#print Singular.Signal.Address.atom
#print Singular.Signal.Address.pair
#print Singular.Signal.Address.triple
#print Singular.Signal.Address.sign
#print Singular.Signal.Address.Has
#print Singular.Signal.Address.twice
#print Singular.Signal.Address.cards
#print Singular.Signal.Address.computed
#print Singular.Signal.Address.test
#print Singular.Signal.Address.LevelsAt
#print Singular.Signal.Address.cast
#print Singular.Signal.Address.doubleAt
#print Singular.Signal.Address.threeAt
#print Singular.Signal.Address.On
#print Singular.Signal.Address.edgeM
#print Singular.Signal.Address.markM
#print Singular.Signal.Literal.eval
#print Singular.Signal.Literal.test
#print Singular.Signal.Literal.someIn
#print Singular.Signal.Literal.implies
#print Singular.Signal.Literal.Runs
#print Singular.Signal.Literal.signed
#print Singular.Signal.Literal.entry
#print Singular.Signal.Literal.listed
#print Singular.Signal.Literal.numberTerm
#print Singular.Signal.Literal.fixed
#print Singular.Signal.Literal.totalM
#print Singular.Signal.Literal.together
#print Singular.Signal.Literal.allPairs
#print Singular.Signal.Literal.branch
#print Singular.Signal.Literal.onLevel
#print Singular.Signal.Literal.allNodes
#print Singular.Signal.Literal.after
#print Singular.Signal.Literal.eventual
#print Singular.Signal.Literal.levels
#print Singular.Signal.Literal.initialM
#print Singular.Signal.Literal.Params
#print Singular.Signal.Literal.gap
#print Singular.Signal.Literal.nextM
#print Singular.Signal.Literal.emptyM
#print Singular.Signal.Literal.readM
#print Singular.Signal.Literal.witness
#print Singular.Signal.Literal.fit
#print Singular.Signal.Literal.pairing
#print Singular.Signal.Literal.relate
#print Singular.Signal.Literal.row
#print Singular.Signal.Literal.column
#print Singular.Signal.Literal.total
#print Singular.Signal.Literal.chooseBit
#print Singular.Signal.Literal.compareM
#print Singular.Signal.Literal.orderM
#print Singular.Signal.Literal.report
#print Singular.Signal.Literal.points
#print Singular.Signal.Literal.modest
#print Singular.Signal.Literal.withMap
#print Singular.Signal.Literal.locateM
#print Singular.Signal.Literal.rows
#print Singular.Signal.Literal.Displays
#print Singular.Signal.Literal.low
#print Singular.Signal.Literal.goes
#print Singular.Signal.Literal.CoversLevels
#print Singular.Signal.Literal.Consistent
#print Singular.Signal.Literal.toThrough
#print Singular.Signal.Literal.node
#print Singular.Signal.Literal.request
#print Singular.Signal.Literal.bits
#print Singular.Signal.Literal.pairM
#print Singular.Signal.Literal.edgesM
#print Singular.Signal.Literal.walk
#print Singular.Signal.Literal.cells
#print Singular.Signal.Literal.forBit
#print Singular.Signal.Literal.output
#print Singular.Signal.Literal.verify
#print Singular.Signal.Literal.graph
#print Singular.Signal.Sentence.Quiz
#print Singular.Signal.Sentence.Out
#print Singular.Signal.Sentence.stages
#print Singular.Signal.Sentence.args
#print Singular.Signal.Sentence.call
#print Singular.Signal.Sentence.core
#print Singular.Signal.Sentence.trial
#print Singular.Signal.Sentence.read
#print Singular.Signal.Sentence.task
#print Singular.Signal.Sentence.compile
#print Singular.Signal.Sentence.sigma
#print Singular.Signal.Sentence.Valid
#print Singular.Signal.Sentence.Reads
#print Singular.Signal.Sentence.Prepared
#print Singular.Signal.Sentence.RightAt
#print Singular.Signal.Sentence.actual
#print Singular.Signal.Sentence.checked
#print Singular.Signal.Sentence.unique
#print Singular.Signal.Sentence.hit
#print Singular.Signal.Sentence.full
#print Singular.Signal.Sentence.value
#print Singular.Signal.Sentence.packed
#print Singular.Signal.Sentence.reply
#print Singular.Signal.Sentence.DenseCheck
#print Singular.Signal.Sentence.Answers
#print Singular.Signal.Sentence.close
#print Singular.Signal.Sentence.Witness
#print Singular.Signal.Sentence.Input
#check Singular.Signal.Adapt.prefixAt
#print axioms Singular.Signal.Adapt.prefixAt
#check Singular.Signal.Adapt.goodAt
#print axioms Singular.Signal.Adapt.goodAt
#check Singular.Signal.Adapt.treeAt
#print axioms Singular.Signal.Adapt.treeAt
#check Singular.Signal.Adapt.productAt
#print axioms Singular.Signal.Adapt.productAt
#check Singular.Signal.Adapt.compatibleKey
#print axioms Singular.Signal.Adapt.compatibleKey
#check Singular.Signal.Adapt.treesClosed
#print axioms Singular.Signal.Adapt.treesClosed
#check Singular.Signal.Adapt.overStep
#print axioms Singular.Signal.Adapt.overStep
#check Singular.Signal.Adapt.startClosed
#print axioms Singular.Signal.Adapt.startClosed
#check Singular.Signal.Adapt.initial
#print axioms Singular.Signal.Adapt.initial
#check Singular.Signal.Adapt.forestClosed
#print axioms Singular.Signal.Adapt.forestClosed
#check Singular.Signal.Adapt.displays
#print axioms Singular.Signal.Adapt.displays
#check Singular.Signal.Adapt.isTree
#print axioms Singular.Signal.Adapt.isTree
#check Singular.Signal.Adapt.independent
#print axioms Singular.Signal.Adapt.independent
#check Singular.Signal.Adapt.treeThin
#print axioms Singular.Signal.Adapt.treeThin
#check Singular.Signal.Adapt.treeSize
#print axioms Singular.Signal.Adapt.treeSize
#check Singular.Signal.Adapt.Split.regular
#print axioms Singular.Signal.Adapt.Split.regular
#check Singular.Signal.Adapt.Split.collection
#print axioms Singular.Signal.Adapt.Split.collection
#check Singular.Signal.Adapt.Split.quotient
#print axioms Singular.Signal.Adapt.Split.quotient
#check Singular.Signal.Adapt.almostBound
#print axioms Singular.Signal.Adapt.almostBound
#check Singular.Signal.Adapt.firstLe
#print axioms Singular.Signal.Adapt.firstLe
#check Singular.Signal.Adapt.expLe
#print axioms Singular.Signal.Adapt.expLe
#check Singular.Signal.Adapt.trackBound
#print axioms Singular.Signal.Adapt.trackBound
#check Singular.Signal.Adapt.patternBound
#print axioms Singular.Signal.Adapt.patternBound
#check Singular.Signal.Adapt.rebase_le
#print axioms Singular.Signal.Adapt.rebase_le
#check Singular.Signal.Adapt.boardRestricts
#print axioms Singular.Signal.Adapt.boardRestricts
#check Singular.Signal.Adapt.profile_eq
#print axioms Singular.Signal.Adapt.profile_eq
#check Singular.Signal.Adapt.boardThin
#print axioms Singular.Signal.Adapt.boardThin
#check Singular.Signal.Adapt.boardDensity
#print axioms Singular.Signal.Adapt.boardDensity
#check Singular.Signal.Adapt.adjustSize
#print axioms Singular.Signal.Adapt.adjustSize
#check Singular.Signal.Adapt.adjustHits
#print axioms Singular.Signal.Adapt.adjustHits
#check Singular.Signal.Adapt.productClosed
#print axioms Singular.Signal.Adapt.productClosed
#check Singular.Signal.Adapt.lowSplit
#print axioms Singular.Signal.Adapt.lowSplit
#check Singular.Signal.Adapt.highSplit
#print axioms Singular.Signal.Adapt.highSplit
#check Singular.Signal.Adapt.sideThin
#print axioms Singular.Signal.Adapt.sideThin
#check Singular.Signal.Adapt.sourceThin
#print axioms Singular.Signal.Adapt.sourceThin
#check Singular.Signal.Adapt.overTrees
#print axioms Singular.Signal.Adapt.overTrees
#check Singular.Signal.Adapt.sourceClosed
#print axioms Singular.Signal.Adapt.sourceClosed
#check Singular.Signal.Adapt.baseClosed
#print axioms Singular.Signal.Adapt.baseClosed
#check Singular.Signal.Adapt.Split.points
#print axioms Singular.Signal.Adapt.Split.points
#check Singular.Signal.Adapt.basis
#print axioms Singular.Signal.Adapt.basis
#check Singular.Signal.Adapt.advance
#print axioms Singular.Signal.Adapt.advance
#check Singular.Signal.Adapt.last
#print axioms Singular.Signal.Adapt.last
#check Singular.Signal.Adapt.priorWidth
#print axioms Singular.Signal.Adapt.priorWidth
#check Singular.Signal.Adapt.Bounds.base
#print axioms Singular.Signal.Adapt.Bounds.base
#check Singular.Signal.Adapt.Bounds.pass
#print axioms Singular.Signal.Adapt.Bounds.pass
#check Singular.Signal.Adapt.Bounds.endStep
#print axioms Singular.Signal.Adapt.Bounds.endStep
#check Singular.Signal.Adapt.boardCC
#print axioms Singular.Signal.Adapt.boardCC
#check Singular.Signal.Adapt.boardClosed
#print axioms Singular.Signal.Adapt.boardClosed
#check Singular.Signal.Adapt.boardBounds
#print axioms Singular.Signal.Adapt.boardBounds
#check Singular.Signal.Adapt.layerBounds
#print axioms Singular.Signal.Adapt.layerBounds
#check Singular.Signal.Adapt.test
#print axioms Singular.Signal.Adapt.test
#check Singular.Signal.Adapt.literals
#print axioms Singular.Signal.Adapt.literals
#check Singular.Signal.Adapt.denseProd
#print axioms Singular.Signal.Adapt.denseProd
#check Singular.Signal.Adapt.sourceDensity
#print axioms Singular.Signal.Adapt.sourceDensity
#check Singular.Signal.Adapt.layerDensity
#print axioms Singular.Signal.Adapt.layerDensity
#check Singular.Signal.Adapt.preDensity
#print axioms Singular.Signal.Adapt.preDensity
#check Singular.Signal.Adapt.bottomDensity
#print axioms Singular.Signal.Adapt.bottomDensity
#check Singular.Signal.Adapt.schedule
#print axioms Singular.Signal.Adapt.schedule
#check Singular.Signal.Adapt.rootClosed
#print axioms Singular.Signal.Adapt.rootClosed
#check Singular.Signal.Adapt.program
#print axioms Singular.Signal.Adapt.program
#check Singular.Signal.Adapt.sideValue
#print axioms Singular.Signal.Adapt.sideValue
#check Singular.Signal.Adapt.branchValue
#print axioms Singular.Signal.Adapt.branchValue
#check Singular.Signal.Adapt.slotSize
#print axioms Singular.Signal.Adapt.slotSize
#check Singular.Signal.Adapt.obtainPlan
#print axioms Singular.Signal.Adapt.obtainPlan
#check Singular.Signal.Adapt.along_eq
#print axioms Singular.Signal.Adapt.along_eq
#check Singular.Signal.Adapt.built
#print axioms Singular.Signal.Adapt.built
#check Singular.Signal.Adapt.construct
#print axioms Singular.Signal.Adapt.construct
#check Singular.Signal.Adapt.Built.trueHeight
#print axioms Singular.Signal.Adapt.Built.trueHeight
#check Singular.Signal.Adapt.Built.powers
#print axioms Singular.Signal.Adapt.Built.powers
#check Singular.Signal.Adapt.Built.correct
#print axioms Singular.Signal.Adapt.Built.correct
#check Singular.Signal.Adapt.actual
#print axioms Singular.Signal.Adapt.actual
#check Singular.Signal.Adapt.space
#print axioms Singular.Signal.Adapt.space
#check Singular.Signal.Adapt.variable_has
#print axioms Singular.Signal.Adapt.variable_has
#check Singular.Signal.Adapt.Has.pair
#print axioms Singular.Signal.Adapt.Has.pair
#check Singular.Signal.Adapt.Has.triple
#print axioms Singular.Signal.Adapt.Has.triple
#check Singular.Signal.Adapt.Has.sign
#print axioms Singular.Signal.Adapt.Has.sign
#check Singular.Signal.Adapt.tested
#print axioms Singular.Signal.Adapt.tested
#check Singular.Signal.Adapt.height_at
#print axioms Singular.Signal.Adapt.height_at
#check Singular.Signal.Adapt.number_at
#print axioms Singular.Signal.Adapt.number_at
#check Singular.Signal.Adapt.On.pair
#print axioms Singular.Signal.Adapt.On.pair
#check Singular.Signal.Adapt.On.triple
#print axioms Singular.Signal.Adapt.On.triple
#check Singular.Signal.Adapt.On.test
#print axioms Singular.Signal.Adapt.On.test
#check Singular.Signal.Adapt.edge_value
#print axioms Singular.Signal.Adapt.edge_value
#check Singular.Signal.Adapt.mark_value
#print axioms Singular.Signal.Adapt.mark_value
#check Singular.Signal.Adapt.anchor
#print axioms Singular.Signal.Adapt.anchor
#check Singular.Signal.Adapt.room
#print axioms Singular.Signal.Adapt.room
#check Singular.Signal.Adapt.infTop
#print axioms Singular.Signal.Adapt.infTop
#check Singular.Signal.Adapt.outer_two
#print axioms Singular.Signal.Adapt.outer_two
#check Singular.Signal.Adapt.largeOuter
#print axioms Singular.Signal.Adapt.largeOuter
#check Singular.Signal.Adapt.stepBelow
#print axioms Singular.Signal.Adapt.stepBelow
#check Singular.Signal.Adapt.stepUp
#print axioms Singular.Signal.Adapt.stepUp
#check Singular.Signal.Adapt.up
#print axioms Singular.Signal.Adapt.up
#check Singular.Signal.Adapt.monotone
#print axioms Singular.Signal.Adapt.monotone
#check Singular.Signal.Adapt.increasingOuter
#print axioms Singular.Signal.Adapt.increasingOuter
#check Singular.Signal.Adapt.low
#print axioms Singular.Signal.Adapt.low
#check Singular.Signal.Adapt.smaller
#print axioms Singular.Signal.Adapt.smaller
#check Singular.Signal.Adapt.short
#print axioms Singular.Signal.Adapt.short
#check Singular.Signal.Adapt.cofinal
#print axioms Singular.Signal.Adapt.cofinal
#check Singular.Signal.Adapt.fits
#print axioms Singular.Signal.Adapt.fits
#check Singular.Signal.Adapt.identityHits
#print axioms Singular.Signal.Adapt.identityHits
#check Singular.Signal.Adapt.Bounds.targets
#print axioms Singular.Signal.Adapt.Bounds.targets
#check Singular.Signal.Adapt.Bounds.preserve
#print axioms Singular.Signal.Adapt.Bounds.preserve
#check Singular.Signal.Adapt.Bounds.succTop
#print axioms Singular.Signal.Adapt.Bounds.succTop
#check Singular.Signal.Adapt.fromHits
#print axioms Singular.Signal.Adapt.fromHits
#check Singular.Signal.Adapt.Bounds.inside
#print axioms Singular.Signal.Adapt.Bounds.inside
#check Singular.Signal.Adapt.Bounds.cap
#print axioms Singular.Signal.Adapt.Bounds.cap
#check Singular.Signal.Adapt.Bounds.ordinal
#print axioms Singular.Signal.Adapt.Bounds.ordinal
#check Singular.Signal.Adapt.stepEq
#print axioms Singular.Signal.Adapt.stepEq
#check Singular.Signal.Adapt.canonical
#print axioms Singular.Signal.Adapt.canonical
#check Singular.Signal.Adapt.includes
#print axioms Singular.Signal.Adapt.includes
#check Singular.Signal.Adapt.identify
#print axioms Singular.Signal.Adapt.identify
#check Singular.Signal.Adapt.limitEq
#print axioms Singular.Signal.Adapt.limitEq
#check Singular.Signal.Adapt.close_eq
#print axioms Singular.Signal.Adapt.close_eq
#check Singular.Signal.Adapt.escape_graph
#print axioms Singular.Signal.Adapt.escape_graph
#check Singular.Signal.Adapt.barrier
#print axioms Singular.Signal.Adapt.barrier
#check Singular.Signal.Adapt.next_card
#print axioms Singular.Signal.Adapt.next_card
#check Singular.Signal.Adapt.omega
#print axioms Singular.Signal.Adapt.omega
#check Singular.Signal.Adapt.guardValue
#print axioms Singular.Signal.Adapt.guardValue
#check Singular.Signal.Adapt.advanceEq
#print axioms Singular.Signal.Adapt.advanceEq
#check Singular.Signal.Adapt.level0
#print axioms Singular.Signal.Adapt.level0
#check Singular.Signal.Adapt.contain
#print axioms Singular.Signal.Adapt.contain
#check Singular.Signal.Adapt.admitted
#print axioms Singular.Signal.Adapt.admitted
#check Singular.Signal.Adapt.only
#print axioms Singular.Signal.Adapt.only
#check Singular.Signal.Adapt.normalize
#print axioms Singular.Signal.Adapt.normalize
#check Singular.Signal.Adapt.RightAt.down
#print axioms Singular.Signal.Adapt.RightAt.down
#check Singular.Signal.Adapt.calibrate
#print axioms Singular.Signal.Adapt.calibrate
#check Singular.Signal.Adapt.trial_value
#print axioms Singular.Signal.Adapt.trial_value
#check Singular.Signal.Adapt.NextOf.unique
#print axioms Singular.Signal.Adapt.NextOf.unique
#check Singular.Signal.Adapt.Initial.correct
#print axioms Singular.Signal.Adapt.Initial.correct
#check Singular.Signal.Adapt.finInit
#print axioms Singular.Signal.Adapt.finInit
#check Singular.Signal.Adapt.stageInit
#print axioms Singular.Signal.Adapt.stageInit
#check Singular.Signal.Adapt.stageNext
#print axioms Singular.Signal.Adapt.stageNext
#check Singular.Signal.Adapt.finiteNext
#print axioms Singular.Signal.Adapt.finiteNext
#check Singular.Signal.Adapt.levelTag
#print axioms Singular.Signal.Adapt.levelTag
#check Singular.Signal.Adapt.finiteTag
#print axioms Singular.Signal.Adapt.finiteTag
#check Singular.Signal.Adapt.sourceBounds
#print axioms Singular.Signal.Adapt.sourceBounds
#check Singular.Signal.Adapt.findWidth
#print axioms Singular.Signal.Adapt.findWidth
#check Singular.Signal.Adapt.valid
#print axioms Singular.Signal.Adapt.valid
#check Singular.Signal.Adapt.shortWidth
#print axioms Singular.Signal.Adapt.shortWidth
#check Singular.Signal.Adapt.filled_single
#print axioms Singular.Signal.Adapt.filled_single
#check Singular.Signal.Adapt.fills_at
#print axioms Singular.Signal.Adapt.fills_at
#check Singular.Signal.Adapt.filled_left
#print axioms Singular.Signal.Adapt.filled_left
#check Singular.Signal.Adapt.filled_right
#print axioms Singular.Signal.Adapt.filled_right
#check Singular.Signal.Adapt.findTable
#print axioms Singular.Signal.Adapt.findTable
#check Singular.Signal.Adapt.survey
#print axioms Singular.Signal.Adapt.survey
#check Singular.Signal.Adapt.below
#print axioms Singular.Signal.Adapt.below
#check Singular.Signal.Adapt.exactToken
#print axioms Singular.Signal.Adapt.exactToken
#check Singular.Signal.Adapt.fromToken
#print axioms Singular.Signal.Adapt.fromToken
#check Singular.Signal.Adapt.Means.down
#print axioms Singular.Signal.Adapt.Means.down
#check Singular.Signal.Adapt.path_exact
#print axioms Singular.Signal.Adapt.path_exact
#check Singular.Signal.Adapt.refineAt
#print axioms Singular.Signal.Adapt.refineAt
#check Singular.Signal.Adapt.Read.down
#print axioms Singular.Signal.Adapt.Read.down
#check Singular.Signal.Adapt.read_iff
#print axioms Singular.Signal.Adapt.read_iff
#check Singular.Signal.Adapt.Fits.down
#print axioms Singular.Signal.Adapt.Fits.down
#check Singular.Signal.Adapt.fits_iff
#print axioms Singular.Signal.Adapt.fits_iff
#check Singular.Signal.Adapt.unmixed
#print axioms Singular.Signal.Adapt.unmixed
#check Singular.Signal.Adapt.less_value
#print axioms Singular.Signal.Adapt.less_value
#check Singular.Signal.Adapt.order_iff
#print axioms Singular.Signal.Adapt.order_iff
#check Singular.Signal.Adapt.Report.sound
#print axioms Singular.Signal.Adapt.Report.sound
#check Singular.Signal.Adapt.proper
#print axioms Singular.Signal.Adapt.proper
#check Singular.Signal.Adapt.Means.of_dense
#print axioms Singular.Signal.Adapt.Means.of_dense
#check Singular.Signal.Adapt.locate
#print axioms Singular.Signal.Adapt.locate
#check Singular.Signal.Adapt.ListAt.all
#print axioms Singular.Signal.Adapt.ListAt.all
#check Singular.Signal.Adapt.ListAt.find
#print axioms Singular.Signal.Adapt.ListAt.find
#check Singular.Signal.Adapt.listedAt
#print axioms Singular.Signal.Adapt.listedAt
#check Singular.Signal.Adapt.complete
#print axioms Singular.Signal.Adapt.complete
#check Singular.Signal.Adapt.node_lt
#print axioms Singular.Signal.Adapt.node_lt
#check Singular.Signal.Adapt.cast_pull
#print axioms Singular.Signal.Adapt.cast_pull
#check Singular.Signal.Adapt.cast_paths
#print axioms Singular.Signal.Adapt.cast_paths
#check Singular.Signal.Adapt.more_at
#print axioms Singular.Signal.Adapt.more_at
#check Singular.Signal.Adapt.decode_at
#print axioms Singular.Signal.Adapt.decode_at
#check Singular.Signal.Adapt.lifted_at
#print axioms Singular.Signal.Adapt.lifted_at
#check Singular.Signal.Adapt.reading
#print axioms Singular.Signal.Adapt.reading
#check Singular.Signal.Adapt.recover
#print axioms Singular.Signal.Adapt.recover
#check Singular.Signal.Adapt.side_iff
#print axioms Singular.Signal.Adapt.side_iff
#check Singular.Signal.Adapt.Accepts.sound
#print axioms Singular.Signal.Adapt.Accepts.sound
#check Singular.Signal.Adapt.genuine
#print axioms Singular.Signal.Adapt.genuine
#check Singular.Signal.Adapt.graph_iff
#print axioms Singular.Signal.Adapt.graph_iff
#check Singular.Signal.Adapt.Check.big
#print axioms Singular.Signal.Adapt.Check.big
#check Singular.Signal.Adapt.Check.enough
#print axioms Singular.Signal.Adapt.Check.enough
#check Singular.Signal.Adapt.Check.test_eq
#print axioms Singular.Signal.Adapt.Check.test_eq
#check Singular.Signal.Adapt.Check.and_eq
#print axioms Singular.Signal.Adapt.Check.and_eq
#check Singular.Signal.Adapt.Check.imp_eq
#print axioms Singular.Signal.Adapt.Check.imp_eq
#check Singular.Signal.Adapt.Check.ex_eq
#print axioms Singular.Signal.Adapt.Check.ex_eq
#check Singular.Signal.Adapt.Check.Runs.family
#print axioms Singular.Signal.Adapt.Check.Runs.family
#check Singular.Signal.Adapt.Check.Runs.all
#print axioms Singular.Signal.Adapt.Check.Runs.all
#check Singular.Signal.Adapt.Check.Runs.some
#print axioms Singular.Signal.Adapt.Check.Runs.some
#check Singular.Signal.Adapt.Check.ranks
#print axioms Singular.Signal.Adapt.Check.ranks
#check Singular.Signal.Adapt.Check.nats
#print axioms Singular.Signal.Adapt.Check.nats
#check Singular.Signal.Adapt.Check.initial
#print axioms Singular.Signal.Adapt.Check.initial
#check Singular.Signal.Adapt.Check.entry_eq
#print axioms Singular.Signal.Adapt.Check.entry_eq
#check Singular.Signal.Adapt.Check.entry_at
#print axioms Singular.Signal.Adapt.Check.entry_at
#check Singular.Signal.Adapt.Check.number_ok
#print axioms Singular.Signal.Adapt.Check.number_ok
#check Singular.Signal.Adapt.Check.fixed_value
#print axioms Singular.Signal.Adapt.Check.fixed_value
#check Singular.Signal.Adapt.Check.edge_eq
#print axioms Singular.Signal.Adapt.Check.edge_eq
#check Singular.Signal.Adapt.Check.zero
#print axioms Singular.Signal.Adapt.Check.zero
#check Singular.Signal.Adapt.Check.one
#print axioms Singular.Signal.Adapt.Check.one
#check Singular.Signal.Adapt.Check.oneBase
#print axioms Singular.Signal.Adapt.Check.oneBase
#check Singular.Signal.Adapt.Check.addLevels
#print axioms Singular.Signal.Adapt.Check.addLevels
#check Singular.Signal.Adapt.Check.forces_all
#print axioms Singular.Signal.Adapt.Check.forces_all
#check Singular.Signal.Adapt.Check.forces_some
#print axioms Singular.Signal.Adapt.Check.forces_some
#check Singular.Signal.Adapt.Check.total_iff
#print axioms Singular.Signal.Adapt.Check.total_iff
#check Singular.Signal.Adapt.Check.together_iff
#print axioms Singular.Signal.Adapt.Check.together_iff
#check Singular.Signal.Adapt.Check.pairs_iff
#print axioms Singular.Signal.Adapt.Check.pairs_iff
#check Singular.Signal.Adapt.Check.branch_iff
#print axioms Singular.Signal.Adapt.Check.branch_iff
#check Singular.Signal.Adapt.Check.or_eq
#print axioms Singular.Signal.Adapt.Check.or_eq
#check Singular.Signal.Adapt.Check.onLevel_iff
#print axioms Singular.Signal.Adapt.Check.onLevel_iff
#check Singular.Signal.Adapt.Check.allNodes_iff
#print axioms Singular.Signal.Adapt.Check.allNodes_iff
#check Singular.Signal.Adapt.Check.after_iff
#print axioms Singular.Signal.Adapt.Check.after_iff
#check Singular.Signal.Adapt.Check.eventual_iff
#print axioms Singular.Signal.Adapt.Check.eventual_iff
#check Singular.Signal.Adapt.Check.level_mem
#print axioms Singular.Signal.Adapt.Check.level_mem
#check Singular.Signal.Adapt.Check.Params.up
#print axioms Singular.Signal.Adapt.Check.Params.up
#check Singular.Signal.Adapt.Check.initial_iff
#print axioms Singular.Signal.Adapt.Check.initial_iff
#check Singular.Signal.Adapt.Check.Runs.ball
#print axioms Singular.Signal.Adapt.Check.Runs.ball
#check Singular.Signal.Adapt.Check.gap_iff
#print axioms Singular.Signal.Adapt.Check.gap_iff
#check Singular.Signal.Adapt.Check.next_value
#print axioms Singular.Signal.Adapt.Check.next_value
#check Singular.Signal.Adapt.Check.empty_iff
#print axioms Singular.Signal.Adapt.Check.empty_iff
#check Singular.Signal.Adapt.Check.read_value
#print axioms Singular.Signal.Adapt.Check.read_value
#check Singular.Signal.Adapt.Check.witness_iff
#print axioms Singular.Signal.Adapt.Check.witness_iff
#check Singular.Signal.Adapt.Check.fit_eq
#print axioms Singular.Signal.Adapt.Check.fit_eq
#check Singular.Signal.Adapt.Check.row_iff
#print axioms Singular.Signal.Adapt.Check.row_iff
#check Singular.Signal.Adapt.Check.column_iff
#print axioms Singular.Signal.Adapt.Check.column_iff
#check Singular.Signal.Adapt.Check.total_present
#print axioms Singular.Signal.Adapt.Check.total_present
#check Singular.Signal.Adapt.Check.choose_iff
#print axioms Singular.Signal.Adapt.Check.choose_iff
#check Singular.Signal.Adapt.Check.compare_value
#print axioms Singular.Signal.Adapt.Check.compare_value
#check Singular.Signal.Adapt.Check.order_all
#print axioms Singular.Signal.Adapt.Check.order_all
#check Singular.Signal.Adapt.Check.order_iff
#print axioms Singular.Signal.Adapt.Check.order_iff
#check Singular.Signal.Adapt.Check.report_iff
#print axioms Singular.Signal.Adapt.Check.report_iff
#check Singular.Signal.Adapt.Check.point_size
#print axioms Singular.Signal.Adapt.Check.point_size
#check Singular.Signal.Adapt.Check.modest.prod
#print axioms Singular.Signal.Adapt.Check.modest.prod
#check Singular.Signal.Adapt.Check.modest.write
#print axioms Singular.Signal.Adapt.Check.modest.write
#check Singular.Signal.Adapt.Check.realize_map
#print axioms Singular.Signal.Adapt.Check.realize_map
#check Singular.Signal.Adapt.Check.withMap_sound
#print axioms Singular.Signal.Adapt.Check.withMap_sound
#check Singular.Signal.Adapt.Check.withMap_ok
#print axioms Singular.Signal.Adapt.Check.withMap_ok
#check Singular.Signal.Adapt.Check.locate_sound
#print axioms Singular.Signal.Adapt.Check.locate_sound
#check Singular.Signal.Adapt.Check.locate_ok
#print axioms Singular.Signal.Adapt.Check.locate_ok
#check Singular.Signal.Adapt.Check.rows_size
#print axioms Singular.Signal.Adapt.Check.rows_size
#check Singular.Signal.Adapt.Check.nat_size
#print axioms Singular.Signal.Adapt.Check.nat_size
#check Singular.Signal.Adapt.Check.list_bound
#print axioms Singular.Signal.Adapt.Check.list_bound
#check Singular.Signal.Adapt.Check.display
#print axioms Singular.Signal.Adapt.Check.display
#check Singular.Signal.Adapt.Check.Displays.meaning
#print axioms Singular.Signal.Adapt.Check.Displays.meaning
#check Singular.Signal.Adapt.Check.Displays.lower
#print axioms Singular.Signal.Adapt.Check.Displays.lower
#check Singular.Signal.Adapt.Check.located
#print axioms Singular.Signal.Adapt.Check.located
#check Singular.Signal.Adapt.Check.lower_sound
#print axioms Singular.Signal.Adapt.Check.lower_sound
#check Singular.Signal.Adapt.Check.lower_ok
#print axioms Singular.Signal.Adapt.Check.lower_ok
#check Singular.Signal.Adapt.Check.point_modest
#print axioms Singular.Signal.Adapt.Check.point_modest
#check Singular.Signal.Adapt.Check.giveNodes
#print axioms Singular.Signal.Adapt.Check.giveNodes
#check Singular.Signal.Adapt.Check.fromThrough
#print axioms Singular.Signal.Adapt.Check.fromThrough
#check Singular.Signal.Adapt.Check.path_criterion
#print axioms Singular.Signal.Adapt.Check.path_criterion
#check Singular.Signal.Adapt.Check.run_point
#print axioms Singular.Signal.Adapt.Check.run_point
#check Singular.Signal.Adapt.Check.row_levels
#print axioms Singular.Signal.Adapt.Check.row_levels
#check Singular.Signal.Adapt.Check.requested
#print axioms Singular.Signal.Adapt.Check.requested
#check Singular.Signal.Adapt.Check.pair_value
#print axioms Singular.Signal.Adapt.Check.pair_value
#check Singular.Signal.Adapt.Check.edges_iff
#print axioms Singular.Signal.Adapt.Check.edges_iff
#check Singular.Signal.Adapt.Check.walk_eq
#print axioms Singular.Signal.Adapt.Check.walk_eq
#check Singular.Signal.Adapt.Check.bit_iff
#print axioms Singular.Signal.Adapt.Check.bit_iff
#check Singular.Signal.Adapt.Check.output_iff
#print axioms Singular.Signal.Adapt.Check.output_iff
#check Singular.Signal.Adapt.Check.less
#print axioms Singular.Signal.Adapt.Check.less
#check Singular.Signal.Adapt.Check.sound
#print axioms Singular.Signal.Adapt.Check.sound
#check Singular.Signal.Adapt.Check.proper
#print axioms Singular.Signal.Adapt.Check.proper
#check Singular.Signal.Adapt.Check.graph_exact
#print axioms Singular.Signal.Adapt.Check.graph_exact
#check Singular.Signal.Adapt.Apply.call_eq
#print axioms Singular.Signal.Adapt.Apply.call_eq
#check Singular.Signal.Adapt.Apply.exact_graph
#print axioms Singular.Signal.Adapt.Apply.exact_graph
#check Singular.Signal.Adapt.Apply.check_sound
#print axioms Singular.Signal.Adapt.Apply.check_sound
#check Singular.Signal.Adapt.Apply.check_dense
#print axioms Singular.Signal.Adapt.Apply.check_dense
#check Singular.Signal.Adapt.Apply.inspect
#print axioms Singular.Signal.Adapt.Apply.inspect
#check Singular.Signal.Adapt.Apply.by_cells
#print axioms Singular.Signal.Adapt.Apply.by_cells
#check Singular.Signal.Adapt.Apply.represent
#print axioms Singular.Signal.Adapt.Apply.represent
#check Singular.Signal.Adapt.Apply.findOrdinal
#print axioms Singular.Signal.Adapt.Apply.findOrdinal
#check Singular.Signal.Adapt.Apply.value_eq
#print axioms Singular.Signal.Adapt.Apply.value_eq
#check Singular.Signal.Adapt.Apply.single
#print axioms Singular.Signal.Adapt.Apply.single
#check Singular.Signal.Adapt.Apply.denseCheck
#print axioms Singular.Signal.Adapt.Apply.denseCheck
#check Singular.Signal.Adapt.Apply.cellAgreement
#print axioms Singular.Signal.Adapt.Apply.cellAgreement
#check Singular.Signal.Adapt.Apply.covered
#print axioms Singular.Signal.Adapt.Apply.covered
#check Singular.Signal.Adapt.Apply.coversAll
#print axioms Singular.Signal.Adapt.Apply.coversAll
#check Singular.Signal.Adapt.Apply.hitDense
#print axioms Singular.Signal.Adapt.Apply.hitDense
#check Singular.Signal.Adapt.Apply.fullDense
#print axioms Singular.Signal.Adapt.Apply.fullDense
#check Singular.Signal.Adapt.Apply.uniqueAt
#print axioms Singular.Signal.Adapt.Apply.uniqueAt
#check Singular.Signal.Adapt.Apply.kept
#print axioms Singular.Signal.Adapt.Apply.kept
#check Singular.Signal.Adapt.Apply.newReals
#print axioms Singular.Signal.Adapt.Apply.newReals
#check Singular.Signal.Adapt.Apply.attach
#print axioms Singular.Signal.Adapt.Apply.attach
#check Singular.Signal.Adapt.Apply.ready
#print axioms Singular.Signal.Adapt.Apply.ready
#check Singular.Signal.Adapt.Apply.treesAt
#print axioms Singular.Signal.Adapt.Apply.treesAt
#check Singular.Signal.Adapt.Apply.relativeAt
#print axioms Singular.Signal.Adapt.Apply.relativeAt
#check Singular.Signal.Adapt.Apply.good
#print axioms Singular.Signal.Adapt.Apply.good
#check Singular.Signal.Adapt.Apply.answers
#print axioms Singular.Signal.Adapt.Apply.answers
#check Singular.Signal.Adapt.Apply.answered
#print axioms Singular.Signal.Adapt.Apply.answered
#check Singular.Signal.Adapt.Apply.overH
#print axioms Singular.Signal.Adapt.Apply.overH
#check Singular.Signal.Adapt.realize
#print axioms Singular.Signal.Adapt.realize
#check Singular.Signal.Adapt.arbitrary
#print axioms Singular.Signal.Adapt.arbitrary
#check Singular.Signal.Adapt.result
#print axioms Singular.Signal.Adapt.result
#print Singular.Signal.Adapt.atKey
#print Singular.Signal.Adapt.Start
#print Singular.Signal.Adapt.Forest
#print Singular.Signal.Adapt.forest
#print Singular.Signal.Adapt.Split
#print Singular.Signal.Adapt.rebase
#print Singular.Signal.Adapt.spot
#print Singular.Signal.Adapt.profile
#print Singular.Signal.Adapt.right
#print Singular.Signal.Adapt.Base
#print Singular.Signal.Adapt.Source
#print Singular.Signal.Adapt.side
#print Singular.Signal.Adapt.under
#print Singular.Signal.Adapt.trees
#print Singular.Signal.Adapt.Bounds
#print Singular.Signal.Adapt.BottomAt
#print Singular.Signal.Adapt.Program
#print Singular.Signal.Adapt.Slots
#print Singular.Signal.Adapt.Origin
#print Singular.Signal.Adapt.root
#print Singular.Signal.Adapt.branchAt
#print Singular.Signal.Adapt.Applies
#print Singular.Signal.Adapt.cohenProjection
#print Singular.Signal.Adapt.relation
#print Singular.Signal.Adapt.along
#print Singular.Signal.Adapt.Built
#print Singular.Signal.Adapt.Correct
#print Singular.Signal.Adapt.Has
#print Singular.Signal.Adapt.LevelsAt
#print Singular.Signal.Adapt.On
#print Singular.Signal.Adapt.δ
#print Singular.Signal.Adapt.top
#print Singular.Signal.Adapt.outer
#print Singular.Signal.Adapt.level
#print Singular.Signal.Adapt.lvl
#print Singular.Signal.Adapt.NoExit
#print Singular.Signal.Adapt.levels
#print Singular.Signal.Adapt.RightAt
#print Singular.Signal.Adapt.Initial
#print Singular.Signal.Adapt.NextOf
#print Singular.Signal.Adapt.Tagged
#print Singular.Signal.Adapt.limit
#print Singular.Signal.Adapt.Token
#print Singular.Signal.Adapt.Ground
#print Singular.Signal.Adapt.Width
#print Singular.Signal.Adapt.size
#print Singular.Signal.Adapt.widthAt
#print Singular.Signal.Adapt.filled
#print Singular.Signal.Adapt.Table
#print Singular.Signal.Adapt.line
#print Singular.Signal.Adapt.Surveys
#print Singular.Signal.Adapt.table
#print Singular.Signal.Adapt.less
#print Singular.Signal.Adapt.token
#print Singular.Signal.Adapt.code
#print Singular.Signal.Adapt.panel
#print Singular.Signal.Adapt.Means
#print Singular.Signal.Adapt.legal
#print Singular.Signal.Adapt.path
#print Singular.Signal.Adapt.Read
#print Singular.Signal.Adapt.Fits
#print Singular.Signal.Adapt.mapping
#print Singular.Signal.Adapt.ChecksOrder
#print Singular.Signal.Adapt.Report
#print Singular.Signal.Adapt.Locates
#print Singular.Signal.Adapt.ListAt
#print Singular.Signal.Adapt.Entry
#print Singular.Signal.Adapt.place
#print Singular.Signal.Adapt.castBits
#print Singular.Signal.Adapt.cell
#print Singular.Signal.Adapt.onEntry
#print Singular.Signal.Adapt.more
#print Singular.Signal.Adapt.book
#print Singular.Signal.Adapt.decode
#print Singular.Signal.Adapt.lifted
#print Singular.Signal.Adapt.see
#print Singular.Signal.Adapt.Accepts
#print Singular.Signal.Adapt.Graph
#print Singular.Signal.Adapt.Check.eval
#print Singular.Signal.Adapt.Check.Runs
#print Singular.Signal.Adapt.Check.Params
#print Singular.Signal.Adapt.Check.modest
#print Singular.Signal.Adapt.Check.rows
#print Singular.Signal.Adapt.Check.Displays
#print Singular.Signal.Adapt.Check.bits
#print Singular.Signal.Adapt.Check.cells
#print Singular.Signal.Adapt.Apply.actual
#print Singular.Signal.Adapt.Apply.packed
#print Singular.Signal.Adapt.Apply.reply
#print Singular.Signal.Adapt.Apply.DenseCheck
#print Singular.Signal.Adapt.Apply.Answers
#print Singular.Signal.Adapt.Heights
#print Singular.Signal.Adapt.Witness
#check Singular.Signal.Release.originalScheme
#print axioms Singular.Signal.Release.originalScheme
#check Singular.Signal.Release.levelValue
#print axioms Singular.Signal.Release.levelValue
#check Singular.Signal.Release.coordinateValue
#print axioms Singular.Signal.Release.coordinateValue
#check Singular.Signal.Release.adjustedScheme
#print axioms Singular.Signal.Release.adjustedScheme
#check Singular.Signal.Release.fromArithmetic
#print axioms Singular.Signal.Release.fromArithmetic
#check Singular.Signal.Release.necessary
#print axioms Singular.Signal.Release.necessary
#check Singular.Signal.Release.criterion
#print axioms Singular.Signal.Release.criterion
#check Singular.Signal.Release.localPower
#print axioms Singular.Signal.Release.localPower
#check Singular.Signal.Release.overL
#print axioms Singular.Signal.Release.overL
#check Singular.Signal.Release.anyGround
#print axioms Singular.Signal.Release.anyGround
#check Singular.Signal.Release.joint
#print axioms Singular.Signal.Release.joint
#check Singular.Signal.Release.existence
#print axioms Singular.Signal.Release.existence
#print Singular.Signal.Release.Scheme
#print Singular.Signal.Release.adjustedTarget
#print Singular.Signal.Release.Preserving
#print Singular.Signal.Release.Adjusted
#print Singular.Signal.Release.Consequence
#print Continuum.Language.PiTwo
#print Continuum.Language.Matrix
#print Continuum.Language.PiTwo.holds
#print Continuum.Language.Rel
#print Continuum.Height.At
