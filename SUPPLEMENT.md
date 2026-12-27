# Power sets at singular cardinals and definable almost disjoint families

[Build and audit](#build-and-audit) · [Theorem D](#theorem-d) · [Theorems E and F](#theorems-e-and-f) · [Theorem G](#theorem-g) · [External interpretation](#external-interpretation) · [Finite results](VERIFICATION.md)

This guide uses the theorem letters of Paper I, version 3. The [paper in this repository](paper/main.pdf) is version 2 and covers A–C. The newer Lean files have three useful entry points.

| Start here | What to inspect |
|---|---|
| [SingularRelease](Singular/SingularRelease.lean#L50) | One formula over the successor of the first singular cardinal. Compare the adjusted and preserving constructions. |
| [SingularMain](Singular/SingularMain.lean#L48) and [SingularUniform](Singular/SingularUniform.lean#L71) | The two good well-orders from constructible names. Compare the fixed sentence with a formula using a cardinal parameter. |
| [OmegaAD.Answer](OmegaAD/Answer.lean#L37) and [OmegaAD.Ccc](OmegaAD/Ccc.lean#L31) | Two universal definitions and two forcing arguments. Only the proper construction takes the countable-support iteration hypotheses. |

For an infinite cardinal $K$, write **plateau** for $2^\nu=K^+$ at every infinite cardinal $\nu\leq K$. **Full preservation** means keeping all cardinals and all ordinal cofinalities of the indicated starting universe. In a good order the collection of proper initial segments itself has the specified existential definition. The constructions in different rows are carried out separately.

## Build and audit

From a checkout at the desired revision, with Git, [Elan](https://github.com/leanprover/elan) and Python 3.9 or later, run

```sh
lake exe cache get
python3 verify.py
```

The first command prepares upstream packages. The [driver](verify.py) checks the [source manifest](SOURCES.sha256) and Git revisions in the [lockfile](lake-manifest.json). It locates Lean 4.36.0 using [lean-toolchain](lean-toolchain), compiles all 2,004 project files in an empty temporary build directory, then runs six fresh kernel replays. Its search path includes that directory and the pinned upstream package libraries. The project's ordinary Lake cache is excluded. The source hash and upstream revisions are checked again at the end. See the [release transcript](REPLAY.txt).

Use `PAPER_JOBS=2 python3 verify.py` for fewer build workers. The defaults are six build workers and one replay at a time. `PAPER_REPLAYS` controls replay concurrency. `PAPER_DETAILS=1` prints the detailed new audit output, including declarations, theorem types and axiom reports. For interactive work, `lake build` uses the normal Lake build directory. For example, after that build run `lake env leanchecker --fresh --verbose SingularRelease`. The [Singular](Singular) folder is a separate Lean source root. Its files retain top-level module names such as `SingularRelease`.

| Import scope | Project modules | Declarations checked | Audit |
|---|---:|---:|---|
| Theorem A | 842 | 18,476 | [AuditTheoremA](AuditTheoremA.lean) |
| Entire finite development, including the consistency supplement | 918 | 19,383 | [Audit](Audit.lean) |
| SingularRelease | 1,256 | 24,995 | [SingularInspect](Singular/SingularInspect.lean) |
| OmegaAD.Answer | 1,431 | 35,124 | [AnswerAudit](OmegaAD/AnswerAudit.lean) |
| OmegaAD.Ccc | 1,341 | 32,999 | [CccAudit](OmegaAD/CccAudit.lean) |

The rows overlap. Counts cover project declarations, including generated ones, in the indicated imports. The driver also compiles the five audits and [Checks](Checks.lean). Each audit inspects every project declaration in its scope and rejects axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The driver verifies named reports and module counts. The three new audits and AuditTheoremA also report their imported module names for direct comparison with the source graph. The original finite audit checks its file list inside Lean. The replay roots are `TheoremA`, `TheoremAConsistency`, `Continuum`, `SingularRelease`, `OmegaAD.Answer` and `OmegaAD.Ccc`.

A theorem of the form $P\to Q$ can pass all these checks with $P$ still to be supplied. The sections below identify the important instances.

## Theorem D

Here $K=\aleph_\omega$. The [ordinary implication](Singular/SingularRelease.lean#L14) starts with satisfaction in the membership structure on sets of hereditary size below $K^+$. The result is the plateau through $K$, including $2^{\aleph_0}=2^{\aleph_\omega}=K^+$. The [sentence](Singular/SingularSignalSentence.lean#L67) uses bounded tests after one universal and one existential block. Its [four tasks](Singular/SingularSignalSentence.lean#L50) demand a fresh real, coverage of each subset, an entry at each ordinal and agreement of entries at the same ordinal. That gives an external enumeration even though the whole list is too large to be one of the quantified objects.

[`Singular.Signal.Release.joint`](Singular/SingularRelease.lean#L50) uses the same `Sentence.sigma` throughout. [`existence`](Singular/SingularRelease.lean#L56) binds the syntax before the ground hypotheses. Neither theorem takes a tree-existence premise. Unfold the conclusions as follows.

- **Adjusted.** The construction from arbitrary grounds can collapse cardinals and keeps $\aleph_1$. If $2^{2^{\aleph_0}}=\aleph_\delta$ in the ground, the old $T=\aleph_{\delta+\omega}$ and $T^+$ serve as the new first singular and its successor. Inspect [the adjusted witness and levels](Singular/SingularAdaptResult.lean#L17) and [its model and power fields](Singular/SingularAdaptActual.lean#L41).
- **Preserving.** Under CH, [`criterion`](Singular/SingularRelease.lean#L31) gives a preserving witness exactly when the ground satisfies $2^K=K^+$. [The witness](Singular/SingularSignalTheorem.lean#L40) includes the upper bound $K^+$ on the size of the forcing, [full preservation and Boolean ZFC](Singular/SingularPreserve.lean#L139), the domain identification, the power comparisons and truth of the sentence. [`necessary`](Singular/SingularRelease.lean#L23) uses the upper comparison and preservation in this package via [persistence of old subsets](Singular/SingularOldSubsets.lean#L24). In ordinary mathematics the old-subset argument applies directly to any preserving extension satisfying the sentence. Necessity of the endpoint equality uses no CH. There is no assertion that CH itself is necessary.
- **Closed power assertions.** [`Scheme`](Singular/SingularReleaseClosed.lean#L11) ranges over `Option ℕ`. The finite cases and the limit case have Boolean value one together. These assertions accompany the single sentence. They do not form an infinitary conjunction in it.

For the branch argument see [fusion](Singular/SingularSignalFusion.lean), [the width and comparison labels](Singular/SingularDiagramLabel.lean), [signed addresses](Singular/SingularSignalSites.lean), [the graph](Singular/SingularLiteralGraph.lean), [the schedule](Singular/SingularSignalSchedule.lean) and [the exact reading](Singular/SingularSignalResult.lean). The written presentation can supply a whole signed code for the labelled tree. The compiled graph asks for the signs at the addresses it reads. A tag distinguishes edges from labels. Comparisons are queried only on their domains. The constructions settle the required tests, and the four tasks suffice for the ordinary implication. Equivalence of the two witness formats on arbitrary structures is not asserted. The finite sentence at height three is unchanged.

## Theorems E and F

**E.** [`Singular.SingularHeight.main`](Singular/SingularMain.lean#L48) gives `Consequences tau` and the implication `InL → Published → CanForce tau`. [`tau`](Singular/SingularOverL.lean#L9) is a different parameter-free sentence at the same height. It implies the plateau and good $\Sigma_1(K)$ orders of $H(K^+)$ and $\mathcal P(K)$, each of type $K^+$. See [`FullWitness` and `BothForced`](Singular/SingularMain.lean#L12) for the two Boolean orders on the same forcing as the sentence. The realization preserves cardinals and cofinalities and has size at most $K^+$.

**F.** [`Singular.Wide.BooleanOrders.uniform`](Singular/SingularUniform.lean#L71) uses [`Wide.Param.phi`](Singular/SingularParamTruth.lean#L21) with the actual cardinal as parameter. Its ordinary implication holds for every infinite $K$. The forcing clause takes `InL`, a singular cardinal of cofinality $\omega$ and the corresponding tree input. There is a separate construction for each such $K$. [`Available`](Singular/SingularUniform.lean#L50) also supplies factor data over each nonempty preorder of size below $K$. Use a dense presentation of that size for an initial forcing of small density in $L$. Full preservation in the relative assertion is measured from the extension by the initial forcing. The widths are chosen above its size. See [histories](Singular/SingularHistory.lean), [the wide record](Singular/SingularWideAddress.lean) and [trimming](Singular/SingularWideTrim.lean).

### What the names must do

The record $A\subseteq K$ lets one evaluate small constructible names. A [clause](Singular/SingularClauses.lean) $(B,D)$ succeeds when some bit in $B$ is present or some bit in $D$ is absent. A name collects the values of subnames whose conditions pass all their clauses. Compare [evaluation](Singular/SingularEval.lean), [the shared challenges](Singular/SingularShared.lean) and [the coverage theorem](Singular/SingularNamedResult.lean). Two arbitrary challenges force agreement of passing records. Evaluating the [canonical list](Singular/SingularListing.lean) in order and taking first occurrences gives the orders.

The needed coverage is by these names. The weaker consequence $H(K^+)\subseteq L[A]$ alone would not establish it. [The cone argument](Singular/SingularConeRead.lean) recovers projected conditions from the record. The [fixed](Singular/SingularReceipt.lean) and [variable](Singular/SingularWideReceipt.lean) constructions supply the evaluation witnesses.

### Inputs for the forcing clauses

- [`SingularProduct.Published`](Singular/SingularPublished.lean#L100) asks for one tree at each odd finite width $\theta=\aleph_{2n+1}$. [`SingularProduct.Moving.Published`](Singular/SingularMovingTrees.lean#L9) ranges over widths $\theta=a^+$ for every infinite cardinal $a<K$ at the indicated singular $K$. Each tree has height $\theta^+$, levels of size at most $\theta$, normality, splitting, bounds for chains of size below $\theta$ and the stated comparability property for synchronized tuples above distinct roots. Lean derives the forest and incompatible-cone tests. In $L$ the external source is the intermediate free, complete tree in the proof of [Brodsky–Rinot, Corollary 1.11](https://arxiv.org/pdf/1507.05651#page=5), with the construction in §4.2 and Theorem 6.2, using [Jensen's diamond as stated by Rinot, Theorem 1.2](https://arxiv.org/pdf/0911.2151#page=3) and GCH.
- [`InL`](Singular/SingularOverL.lean#L21) says that every set belongs to the empty-predicate class. Identifying this class with $L$ uses the inner-model criterion and minimality in [Jech, Chapter 13](https://doi.org/10.1007/3-540-44761-X). [`LocalGround`](Singular/SingularLocalInput.lean#L8) restricts coverage to hereditary size at most $K$. The reduction from constructibility of all subsets of $K$ uses [`Inner.Jech`](Singular/SingularLocalGround.lean#L25), giving the indicated pairing and collapse facts. Compare [the local E result](Singular/SingularLocalGround.lean#L110) and [the local F result](Singular/SingularLocalExtension.lean#L14).
- [`Factors.cohenIntermediate` and `localIntermediate`](Singular/SingularCohenResult.lean#L71) factor the E witness over complete subalgebras of the Cohen algebra for at most $K$ reals. Identifying a given intermediate ZFC universe with such an extension uses the [intermediate-model theorem, Fuchs–Hamkins–Reitz, Fact 11](https://arxiv.org/pdf/1107.4776#page=4). Take the quotient at the actual restricted generic. The forcing theorem interprets the projection and quotient data.

### Other heights and limitations

[`smallGround`](Singular/SingularFirstSmall.lean), [`genericGrounds`](Singular/SingularGenericGrounds.lean#L59) and [`finiteMultiples`](Singular/SingularBlocksResult.lean#L46) use their own fixed-height tests and the stated tree inputs. The general set-generic case permits intermediate collapses. [Descent](Singular/SingularReflection.lean#L57) explains the need for a parameter to give incompatible continuum prescriptions uniformly by a single $\Pi_2$ formula. [The involution](Singular/SingularAgreement.lean) concerns agreement under reindexing.

The measurable obstruction to coverage by one predicate uses [`ModelTheorem`](Singular/SingularInnerEval.lean), the [`Martin` reflection hypothesis](Singular/SingularSharp.lean#L24) and a measurable above the relevant bound. Compare [Martin, Theorem 3.4.18 and Corollaries 3.4.19–20](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=176). The size bound applies to members of the reflected level. [Survival of unbounded measurables](Singular/SingularSurvival.lean#L44) is separate. This obstruction concerns the witness used for the good orders. D has no such coverage requirement.

## Theorem G

The question is [Lücke–Müller 10.5(i)](https://arxiv.org/pdf/2110.01468#page=37). Here the formula defining a family is evaluated in the universe. The proposed member must carry its own evidence. A universal challenge can expose an invalid reading, including a purported Suslin product with an uncountable antichain. The construction makes every passing description give the same dictionary, even when the descriptions are new.

[`OmegaAD.answer`](OmegaAD/Answer.lean#L37) combines literal interpretation, preparation and two forcing implications. Both use the tree inputs below. The definitions have sole parameter $\omega_1$. Each family is almost disjoint, nonmaximal and of size $2^{\aleph_1}$. The second requires every member to be stationary.

| Route | Starting hypotheses for coding | Additional conclusions |
|---|---|---|
| [`ccc_endpoint`](OmegaAD/Ccc.lean#L31) | Diamond at $\omega_1$ and the two tree inputs | ccc forcing makes $2^{\aleph_0}$ and $2^{\aleph_1}$ equal the starting $2^{\aleph_1}$. The endpoint also records failure of diamond. |
| [`refinement`](OmegaAD/Answer.lean#L24) | Diamond, CH, $2^{\aleph_1}=\aleph_2$, both tree inputs and `CS.Preservation` | Proper $\aleph_2$-cc forcing adding no reals, preserving the indicated powers, with a closed copy and projection result for the first family. |

Diamond already implies CH in ordinary mathematics. The refined Lean statement takes CH explicitly. [Adjustments](OmegaAD/Adjustments.lean) and [diamond preparation](OmegaAD/DiamondPrep.lean) are separate step results. Recompute the cardinals at the start of each step. The preliminary collapses can change small cardinals. The coding conclusions refer to the prepared ground.

### Reading a name

[`formula`, `six`, `inV` and `boolean_any`](OmegaAD/Definition.lean) give the two bounded matrices with six universally assigned auxiliary sets, their ordinary readings and their Boolean readings. The member and the height are separate arguments. See the [marker tests](OmegaAD/Markers.lean), [tree syntax](OmegaAD/TreeSyntax.lean), [pattern comparison](OmegaAD/PatternSyntax.lean), [rigidity](OmegaAD/Ordinary.lean) and [designated ground certificate](OmegaAD/Direct.lean). At block zero a constant presentation gives the empty strict comparison. [`Model.Semantics`](OmegaAD/SetSemantics.lean) identifies membership for every Boolean set name, compares each family with the full power set and includes the universal club test in the stationary case. Ground diamond guesses on old strings suffice for the lower bound. No guessing assumption about all new strings enters the size proof.

### Two tree inputs

1. [`Tail.AS22`](OmegaAD/PatternInput.lean#L27) takes diamond and **any** downward closed pattern on nonempty finite supports containing every singleton. It asks for the [tree data](OmegaAD/Tail.lean) on strict tails, with extensions, splitting and distinct limit histories, the comparability test for every protected product and special colorings for the other supports. Roots have distinct **tagged nodes**, allowing several roots from one tree. This is the presentation used from [Abraham–Shelah, Theorem 2.2 and §2.3](https://arxiv.org/pdf/math/9812115#page=15). The bare property of being Aronszajn would not give this input.
2. [`Tree.AS61`](OmegaAD/Least.lean#L13) is the comparison input in the name formulation of [Abraham–Shelah, Lemma 6.1](https://arxiv.org/pdf/math/9812115#page=36). It assumes closure points for the ambient order, the product tests within a fixed permitted support, a normal Suslin target at a condition and a product forcing a branch. The number of tagged roots is minimal even after strengthening within that support. The conclusion gives a [club comparison](OmegaAD/Copies.lean) below a strengthening. In the intermediate model a smaller witness could be named below a condition deciding its finite roots. Taking a name for the comparison uses the forcing theorem. The [restriction to cones](OmegaAD/Branch.lean), minimization and [activation test](OmegaAD/Active.lean) are separate Lean arguments.

The formal active case is a normal Suslin target with no protected copy available below the condition. This suffices because a final Suslin tree was Suslin when its code was considered. The [finite-support construction](OmegaAD/Direct.lean#L43) uses free coordinates in its finite maps for new reals. [The power comparisons](OmegaAD/Powers.lean) hold on the same order. This route does not use `CS.Preservation`.

### The proper iteration

[`Spec.local_step`](OmegaAD/Specialist.lean) verifies specialization, towers, simple completeness, the isomorphism condition and preservation for the specified tree and model data. See [models](OmegaAD/Models.lean), [local parameters and passing filters](OmegaAD/Local.lean), [towers](OmegaAD/TowerLimit.lean) and [isomorphisms](OmegaAD/Isomorphism.lean). A local request has a trigger. Its projection must be fulfilled at every stronger condition. A coherent promise associated with the trigger supplies just that property. Interpreting these data on collapses of elementary submodels and the simple system over $H(\omega_1)$ is an external mathematical step.

[`CS.test`](OmegaAD/Criteria.lean#L33) verifies the local alternative. The [stage descriptions](OmegaAD/Display.lean) allow repetitions and mixtures of names. A long promise can be new even when each countable row is old. [Coverage](OmegaAD/Coverage.lean) uses names for individual rows. [The run](OmegaAD/CSRun.lean) and [the resulting order](OmegaAD/Refinement.lean) use the four fields of [`CS.Preservation`](OmegaAD/CSTheorems.lean#L15) on the indicated initial segments. The fields are hypotheses.

| Field | Ordinary iteration result used to interpret it |
|---|---|
| `proper` | The proper countable-support iteration theorem. |
| `noReals` | The tower and simple completeness hypotheses in [Switzer, Definitions 2.1–2.4 and Theorem 2.5](https://arxiv.org/pdf/2002.08206#page=2), using Shelah's iteration theorem. |
| `chain` | The proper isomorphism condition under CH at length $\omega_2$. See [Mildenberger–Shelah, Definition 2.12 and the preceding application](https://shelah.logic.at/files/94579/951.pdf#page=10). The formal field also takes the higher power hypothesis. |
| `suslin` | Preservation of each fixed Suslin product in a proper countable-support iteration, as in [Krueger, Theorem 2.2](https://arxiv.org/pdf/2202.06144#page=2). |

[`Further`](OmegaAD/Consequences.lean) includes a closed copy in the bounded topology and the projection for universal relations with the indicated variables. The nonempty fibers have full size. Both use the first family, before adding the stationarity test. [Closedness](OmegaAD/ClosedCopy.lean) uses a bounded test of the two possible next markers. The [projection](OmegaAD/ProjectedValue.lean) does not select a witness in each fiber.

### Large cardinals

[`Retained`](OmegaAD/Preservation.lean) includes size bounds for the forcing and its Boolean completion and a [measurable lift](PaperII/MeasureLift.lean) on Boolean subsets. Supercompact preservation takes [`Inamdar23` and `Inamdar29`](Continuum/SmallPreservation.lean), as explained in the [finite guide](VERIFICATION.md#background-results). These use [Inamdar, Lemmas 23–24 and Theorem 29](https://eprints.illc.uva.nl/id/eprint/689/1/X-2013-02.text.pdf#page=9). For Woodin cardinals one uses the verified smallness bounds with the external [Hamkins–Woodin corollary](https://arxiv.org/pdf/math/9808124#page=5). With the indicated Woodins and measurable, compare the obstruction to existential definability in [Lücke–Müller, Theorem 1.6(ii)](https://arxiv.org/pdf/2110.01468#page=4). These families concern part (i) of the question.

## External interpretation

The calculations in Lean concern ordinary sets represented by `ZFSet` and Boolean-valued sets for particular orders. The usual forcing theorem connects Boolean value one to generic extensions. The successive applications to different grounds, the identification with the conventional inner models, and the iteration and preservation results specified above require those mathematical interpretations. The finite [Flypitch consistency argument](TheoremAConsistency.lean) is a separate theorem in Lean's metatheory. This release makes no claim of a formal syntactic derivation of D–G inside object ZFC.

The source tree shares [Continuum](Continuum) and the adapted [Flypitch4](Flypitch4/README.md) library with A–C. The additional imports include the complete-subalgebra arguments in [ContinuumChoice](ContinuumChoice), forcing and iteration infrastructure in [Moore](Moore) and [Neutral](Neutral), and the two measure files in [PaperII](PaperII). These are source module names. All required project imports are included in this repository. See [licenses and credit](LICENSE.md).
