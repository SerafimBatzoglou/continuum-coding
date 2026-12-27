import OmegaAD.PatternOutput
import PaperII.MeasureLift
import Continuum.SmallPreservation

/-! Use the existing Boolean ultrafilter and normal-fine interfaces.
Woodin preservation itself is the external small-forcing theorem.
Smallness of both the order and its Boolean completion is explicit. -/
noncomputable section
namespace OmegaAD
open Continuum Preparation Large Cardinal
variable {P : Type} [Preorder P] [Nonempty P] {δ : Cardinal.{0}}

theorem omega_lt (d : δ.IsInaccessible) : ℵ₁ < δ :=
  (aleph_one_le_iff.mpr (cantor _)).trans_lt (d.isStrongPrelimit d.aleph0_lt)

theorem lambda_lt (d : δ.IsInaccessible) : Forcing.Lambda < δ :=
  d.isStrongPrelimit (omega_lt d)

structure SmallAt (P : Type) [Preorder P] (δ : Cardinal.{0}) : Prop where
  order : #P < δ
  boolean : #(Value P) < δ
  cards : ∀ κ ≥ δ, Preserved P κ

structure Retained (P : Type) [Preorder P] : Prop where
  small : ∀ δ, δ.IsInaccessible → SmallAt P δ
  measurable : ∀ δ, PaperII.Measurable δ →
    Preserved P δ ∧ Nonempty (PaperII.MeasureName P δ)
  supercompact : Inamdar23 → Inamdar29 → ∀ δ, Supercompact δ → Survives δ P

omit [Nonempty P] in
theorem smallAt (size : #P < δ) (d : δ.IsInaccessible) : SmallAt P δ :=
  ⟨size,completion_size d (DenseSize.of_size le_rfl) size,
    fun _ l => Moore.Iteration.preserved_above d.isRegular d.aleph0_lt
      (Neutral.Long.Weak.small_chain size) l⟩

theorem retained (size : ∀ δ, δ.IsInaccessible → #P < δ) : Retained P := by
  refine ⟨fun _ d => smallAt (size _ d) d,?_,?_⟩
  · intro δ h
    let d := h.some.inaccessible
    exact ⟨(smallAt (size _ d) d).cards δ le_rfl,⟨h.some.name (size _ d)⟩⟩
  · intro a b δ h
    exact Large.preserves a b h (DenseSize.of_size le_rfl) (size _ (a _ h))

omit [Nonempty P] in
theorem uncollapsed (cc : ChainCondition ℵ₁ P) : Uncollapsed P :=
  fun _ l => Moore.Iteration.preserved_above isRegular_aleph_one aleph0_lt_aleph_one
    cc (aleph_one_le_iff.mpr l)

end OmegaAD
