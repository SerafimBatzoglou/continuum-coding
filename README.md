# Low-complexity coding, the continuum function, and definable well-orders

**[Serafim Batzoglou](https://orcid.org/0009-0009-1513-8452)** · December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Verification guide](VERIFICATION.md) · [Main Lean statements](Checks.lean) · [Assumptions](VERIFICATION.md#background-results) · [Citation](CITATION.cff)

Can a single parameter-free $\Pi_2$ sentence over $H(\omega_3)$ determine that the continuum is $\aleph_3$? This is [Question 5.3 of Asperó and Schindler](https://epubs.siam.org/doi/10.1137/25M180295X).

For each fixed finite $n\geq 3$, the construction gives a sentence $\sigma_n$ in the language of membership for which

$$
H(\omega_n)\models\sigma_n \quad\Longrightarrow\quad
2^{\aleph_0}=2^{\aleph_1}=\cdots=2^{\aleph_{n-1}}=\aleph_n.
$$

The formalization also constructs a forcing order on which **the same generated sentence** has Boolean value one. Each height has its own forcing. The initial arithmetic adjustment may collapse larger ground cardinals. A ground-model supercompact can be preserved.

## Where to start

| Result | Lean entry points |
| --- | --- |
| A. Construct the sentence and prove the implication | [`Executable.generate` and `Executable.plateau`](Continuum/Generator.lean) |
| A. Force the sentence and the power equalities | [`Raised.generated`](Continuum/RaisedSentence.lean) |
| B. Prescribe a set of countable ordinals with a fixed existential test | [`Prescribe.localized_prescription`](Continuum/LocalPrescription.lean) and [`Prescribed.sets`](Continuum/PrescriptionSets.lean) |
| C. Define good well-orders and the nonstationary ideal from one cardinal | [`Unified.consequences`](Continuum/UnifiedConsequences.lean) |
| C. Realize these conclusions while preserving a supercompact | [`Raised.force_all`](Continuum/RaisedConsequences.lean) |
| Relative consistency | [`Relative.reduction` and `Relative.refute`](Continuum/ConsistencyReduction.lean) |

The [verification guide](VERIFICATION.md) maps the paper to the formalization. Across the development, ten explicit hypotheses supply standard background results. The generic-extension interpretation and final relative-consistency inference use external metatheorems. The formalization works in Lean's set and Boolean-valued semantics.

## Reproduce the checks

Section 13 of the paper cites [proof revision `57dc608cd9bd`](https://github.com/SerafimBatzoglou/continuum-coding/tree/57dc608cd9bdfd0e86caa7f04d36095facd25d4a). The paper was added in the next commit without changing the proofs. To rebuild the PDF, run `pdflatex -no-shell-escape main.tex` three times in the `paper/` directory.

Install Git and [Elan](https://github.com/leanprover/elan). Run these commands from the repository root. The toolchain and dependencies are pinned. The first command fetches precompiled mathlib artifacts.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker --fresh --verbose Continuum
lake env lean Checks.lean
```

The audit covers 19,305 declarations in 911 modules, including the root and eight Flypitch4 modules. The final command prints the background hypotheses and the types of the principal results. See [the verification record](VERIFICATION.md#reproduction) for details.

## Contributions and licenses

Serafim Batzoglou selected the problem, directed the research and requested the formalization. GPT 6.3 Astra in OpenAI Codex developed the arguments, assisted with the literature search, wrote the Lean proofs and drafted the manuscript. Independent human verification of the proofs is not claimed.

[Apache 2.0 for code and CC BY 4.0 for original documentation and the paper](LICENSE.md) · [Flypitch attribution and modifications](Flypitch4/README.md)
