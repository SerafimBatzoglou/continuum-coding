import Continuum.LocalIteration

/-! # One forcing for the ordinal parameters selected by the first generic -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation

variable {B : Set Mu} {J : Type} {X I : J → Type}
    [∀ j, LinearOrder (I j)] [∀ j, WellFoundedLT (I j)]
    {T : ∀ j, Trees (WithCohen B (X j)) (I j)}
    (C : ChoiceName (A.SplitOrder B) J) (D : ∀ j, Plan (T j))

abbrev Mixture := ChosenOrder fun j => Selected (D j) (C.value j)

def mixFirst : Projection (Mixture C D) (A.SplitOrder B) :=
  ChosenOrder.combine fun j => chosenFirst (D j) (C.value j)

omit [∀ j, WellFoundedLT (I j)] in
theorem active_dense (p : A.SplitOrder B) :
    ∃ r : Mixture C D, (mixFirst C D).proj r ≤ p := by
  have m : (⨆ i, C.value i).atCond p := by rw [C.total]; trivial
  obtain ⟨q,l,j,g⟩ := (some_at ..).mp m p le_rfl
  exact ⟨⟨j,⟨(D j).start (⟨q,⊤⟩,⊤),g⟩⟩,l⟩

instance : Nonempty (Mixture C D) := by
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  obtain ⟨r,_⟩ := active_dense C D (Classical.arbitrary _)
  exact ⟨r⟩

omit [∀ j, WellFoundedLT (I j)] in
theorem mix_quotient (cc : ∀ j, (selectedTail (D j) (C.value j)).QuotientCC ℵ₁) :
    (mixFirst C D).QuotientCC ℵ₁ :=
  ChosenOrder.quotient (fun j => chosenFirst (D j) (C.value j)) C (fun _ x => x.property)
    (fun j => compose_cc (product_quotient _ _) (cc j))

theorem mixed_exact (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (cc : ∀ j, (selectedTail (D j) (C.value j)).QuotientCC ℵ₁) :
    UniformAt B (Mixture C D) := by
  have chain := split_cc ch (mix_quotient C D cc)
  intro χ h i
  rw [Compiled.test_eq_of_bound chain.collects h]
  apply Value.ext
  rintro ⟨j,x⟩
  let _ : Nonempty (Selected (D j) (C.value j)) := ⟨x⟩
  rw [ChosenOrder.local_test]
  have m := local_iteration_exact (D j) (C.value j) ch (cc j) χ h i
  have k := split_cc ch (compose_cc (product_quotient _ _) (cc j))
  rw [Compiled.test_eq_of_bound k.collects h] at m
  rw [m]
  rfl

end Continuum.Iteration.Prescribe
end
