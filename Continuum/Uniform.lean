module

public import Continuum.Absoluteness
public import Continuum.TestFormula

/-! # The single existential test E for all hereditary heights (unified §3) -/

@[expose] public section
namespace Continuum.Language.TestFormula
open Hereditary Assembly Cardinal

/-- The witness must be in a transitive set injecting into the κ argument.
This removes any possible dependence on larger witnesses in a larger H. -/
noncomputable def uniform : Existential Bit := formula.fromSmall Bit.k

theorem uniform_iff {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) (i : Mu) :
    uniform.inClass (Existential.embed hχ ∘ bitArgs M K (atMu i).val) ↔ Test.E i :=
  (Existential.guarded_iff hχ formula Bit.k _ rfl).trans (accurate i)

theorem uniform_inV (i : Mu) :
    uniform.inV (Subtype.val ∘ bitArgs M K (atMu i).val) ↔ Test.E i := by
  let v := bitArgs M K (atMu i).val
  exact ⟨fun h => (accurate i).mp (formula.guarded_down Bit.k v h),
    fun h => uniform.upward closed₃ v (formula.guarded_up Bit.k v rfl ((accurate i).mpr h))⟩

theorem uniform_accurate : Instance.Accurate uniform := by
  intro i
  let v := bitArgs M K (atMu i).val
  exact ⟨fun h => (uniform_inV i).mp (uniform.upward closed₃ v h),
    fun h => formula.guarded_up Bit.k v rfl ((accurate i).mpr h)⟩

theorem exact_truth_set {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) {S : Set Mu}
    (yes : ∀ i ∈ S, Test.E i) (no : ∀ i ∉ S, ¬ Test.E i) :
    {i | uniform.inClass (Existential.embed hχ ∘ bitArgs M K (atMu i).val)} = S := by
  ext i
  rw [Set.mem_ofPred,uniform_iff]
  exact ⟨fun h => by_contra fun hn => no i hn h, yes i⟩

end Continuum.Language.TestFormula
