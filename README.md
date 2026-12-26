# Low-complexity coding, the continuum function, and definable well-orders

**[Serafim Batzoglou](https://orcid.org/0009-0009-1513-8452)** · December 2026

[Paper v2 (PDF)](paper/main.pdf) · [LaTeX v2](paper/main.tex) · [Verification guide](VERIFICATION.md) · [Main Lean statements](Checks.lean) · [Assumptions](VERIFICATION.md#background-results) · [Citation](CITATION.cff)

Can a single parameter-free $\Pi_2$ sentence over $H(\omega_3)$ determine that the continuum is $\aleph_3$? This is [Question 5.3 of Asperó and Schindler](https://epubs.siam.org/doi/10.1137/25M180295X).

For each fixed finite $n\geq 3$, the construction gives a sentence $\sigma_n$ in the language of membership for which

$$
H(\omega_n)\models\sigma_n \quad\Longrightarrow\quad
2^{\aleph_0}=2^{\aleph_1}=\cdots=2^{\aleph_{n-1}}=\aleph_n.
$$

**Theorem A is fully verified in Lean 4 in its semantic and Boolean-valued formulation.** [TheoremA.verified](TheoremA.lean) takes only $n$ and a proof of $3\le n$. A single forcing for this $n$ gives **the same generated sentence** and all the displayed equalities Boolean value one. The specialization `TheoremA.question53` has no hypotheses. The four former inputs to the forcing proof now have [Lean proofs](VERIFICATION.md#four-inputs-now-proved).

Each height has its own forcing. The initial arithmetic adjustment may collapse larger ground cardinals. The construction of Theorem A uses no large cardinal. The additional assertion about preserving a ground-model supercompact uses separate [background results](VERIFICATION.md#background-results).

## Where to start

| Result | Lean entry points |
| --- | --- |
| A. Construct the sentence and prove the implication | [`Executable.generate` and `Executable.plateau`](Continuum/Generator.lean) |
| A. Both clauses, the explicit Boolean model and Question 5.3 | [`TheoremA.verified`, `explicitModel` and `question53`](TheoremA.lean) |
| A. Flypitch consistency supplement | [`TheoremA.target`, `jointModel` and `consistent`](TheoremAConsistency.lean) |
| B. Prescribe a set of countable ordinals with a fixed existential test | [`Prescribe.localized_prescription`](Continuum/LocalPrescription.lean) and [`Prescribed.sets`](Continuum/PrescriptionSets.lean) |
| C. Define good well-orders and the nonstationary ideal from one cardinal | [`Unified.consequences`](Continuum/UnifiedConsequences.lean) |
| C. Realize these conclusions while preserving a supercompact | [`Raised.force_all`](Continuum/RaisedConsequences.lean) |
| §11. Supercompact relative consistency | [`Relative.reduction` and `Relative.refute`](Continuum/ConsistencyReduction.lean) |

The [consistency supplement](TheoremAConsistency.lean) rules out a Flypitch derivation of contradiction from ZFC together with the relativized sentence and the power equalities. This is a proof in Lean's metatheory. The generic-extension reading uses the forcing theorem externally. The [verification guide](VERIFICATION.md) gives the scope of each result and explains the separate relative-consistency inference in §11.

## Reproduce the checks

Install Git, [Elan](https://github.com/leanprover/elan) and Python 3.9 or later. From the repository root, fetch the pinned upstream cache, then run the clean build, axiom audits and fresh kernel replays.

```sh
lake exe cache get
python3 verify.py
```

The [replay record](REPLAY.txt) covers the main theorem, the consistency supplement and the original library. The whole development has 19,383 declarations in 918 modules, including the 18,476 in 842 modules used by Theorem A. See [reproduction instructions](VERIFICATION.md#reproduction) for individual Lake commands and source hashes.

## Versions

**Version 2.** [The revised paper](paper/main.pdf) cites [proof revision `fcb0229ae498`](https://github.com/SerafimBatzoglou/continuum-coding/tree/fcb0229ae4984e61b88bc7a739fe6cb58d357662). The four background results used in Theorem A are now proved. Section 13 describes the proof, the Flypitch supplement and the other results’ dependencies.

[Hexagon v1](https://hexagonmath.org/2612.07785v1) cites [proof revision `57dc608cd9bd`](https://github.com/SerafimBatzoglou/continuum-coding/tree/57dc608cd9bdfd0e86caa7f04d36095facd25d4a). Its [PDF and TeX](https://github.com/SerafimBatzoglou/continuum-coding/tree/0014dd09138fafe8fe7f28022d704603a3eff945/paper) remain available.

To rebuild the revised PDF, run `pdflatex -no-shell-escape main.tex` three times in `paper/`. The released PDF was built with TeX Live 2025. [Checksums](paper/SHA256SUMS) identify the distributed files.

## Contributions and licenses

Serafim Batzoglou selected the problem, directed the research and requested the formalization. GPT 6.3 Astra in OpenAI Codex developed the arguments, assisted with the literature search, wrote the Lean proofs and drafted the manuscript. OpenAI Codex also prepared this revision. Independent human verification of the proofs is not claimed.

[Apache 2.0 for code and CC BY 4.0 for original documentation and the paper](LICENSE.md) · [Flypitch attribution and modifications](Flypitch4/README.md)
