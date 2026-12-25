import Continuum.AdjustmentProjection
import Continuum.ProductCollection

/-! # Simultaneous local collection at the exact sizes of the collapsed intervals -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}


theorem Iterated.collect (it : Iterated n P) (j : ℕ) : CollectsAt (width j) P := by
  obtain ⟨π,onto⟩ := it.presentation
  exact collect_product (height_reg j) (tail_closed n j) (small_first n j) (cut n j).symm π onto



theorem Iterated.data (it : Iterated n P) : StageData P n := by
  cases it with
  | zero => exact start
  | succ s _ => exact s.next

variable [Nonempty P]

theorem domain_after_collapse (inf : ℵ₀ ≤ μ)
    (hits : ∀ I : Type, #I ≤ μ → Nonempty (Hits P κ I)) (x : Obj P) :
    x ∈ᴮ domain μ P ≤ SmallName.Internal.small x (ground P κ.ord) := by
  intro p m
  apply (SmallName.Internal.small_iff ..).mpr
  intro q l
  obtain ⟨r,k,j,e⟩ := (family_mem ..).mp m q l
  obtain ⟨I,sz,g,cl,i,eq⟩ := subtree inf j.name
  obtain ⟨h⟩ := hits I sz
  obtain ⟨f,hf⟩ := h.cover g r
  refine ⟨r,k,family g,f,?_,closed_transitive g cl r,hf⟩
  rw [← show g i = j.name.interpretation from eq] at e
  exact mem_subst (eq_flip e) (eq_refl _ _) (family_entry g i r)

end Continuum.Preparation.Batch
end
