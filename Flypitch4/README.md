# Boolean-valued sets and first-order ZFC

The eight Lean sources in this directory adapt the [Lean 4 port](https://github.com/ianklatzco/flypitch/tree/ad649f89e9f3107b7e2ea97a58b2eafdfc80b815/flypitch4) by Ian Klatzco and Claude of [Flypitch](https://github.com/flypitch/flypitch) by Jesse Han and Floris van Doorn. Copyright 2019 The Flypitch Project. The [Apache 2.0 license](LICENSE) applies.

The adaptation retains the modules needed for `bSet_models_ZFC`. It omits the later specialization to CH and adjusts elaboration, simplification proofs, theorem names and instances for Lean 4.36 and the pinned mathlib. The ZFC axiom definitions and the statement of the model theorem are retained. The theory uses strong collection, Zorn's lemma and named operations for pairing, union, power set, the least infinite ordinal and the empty set. The Boolean algebra in the model theorem is in universe zero.

The upstream helper `bSet.Card` in `BvmExtras.lean` puts the larger ordinal in the domain of the surjection. This development uses its own cardinal definitions. The Boolean model theorem is independent of that helper.

See [Han and van Doorn, A formal proof of the independence of the continuum hypothesis](https://doi.org/10.1145/3372885.3373826).
