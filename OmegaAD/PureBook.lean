import OmegaAD.Pure

/-! Ordinary evaluation of the sheet, using extensional membership
in a book. The specialization order is recovered on the nose. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Set OmegaAD.Tree OmegaAD.Spec Neutral.Long
variable {A : Ground} {P : Type} [Preorder P]

def checkSheet (p : Cond A) : Sheet Unit :=
  ⟨p.ht,p.pay,p.off,checkScroll '' p.book,p.count.image _⟩

theorem ready_check (p : Cond A) : (checkSheet p).Ready (A.name Unit) () := by
  refine ⟨fun _ _ _ _ _ _ k v => p.strict k v,?_,?_,?_⟩
  · rintro _ ⟨Γ,_,rfl⟩
    exact good_check Γ
  · rintro _ ⟨Γ,m,rfl⟩
    exact p.early _ m
  · rintro _ _ _ ⟨Γ,m,rfl⟩ t e
    obtain rfl := (show (⟨Γ.family p.ht,Γ.small p.ht⟩ : Leaf) = t from e)
    exact p.honors _ m

theorem ready_iff (x : Sheet Unit) :
    x.Ready (A.name Unit) () ↔ ∃ p : Cond A, checkSheet p = x := by
  refine ⟨?_,by rintro ⟨p,rfl⟩; exact ready_check p⟩
  intro h
  let S := checkScroll (A := A) ⁻¹' x.book
  let p : Cond A := {
    ht := x.ht
    pay := x.pay
    off := x.off
    strict := fun k w => h.strict () le_rfl _ _ _ _ k w
    book := S
    count := x.few.preimage (checkScroll_inj A)
    early := fun Γ m => h.early (checkScroll Γ) m
    honors := fun Γ m =>
      h.honors () le_rfl (checkScroll Γ) m ⟨Γ.family x.ht,Γ.small x.ht⟩ rfl }
  have e : checkScroll '' S = x.book := by
    apply Subset.antisymm (image_preimage_subset ..)
    intro u k
    obtain ⟨Γ,rfl⟩ := (good_iff u).mp (h.good _ k)
    exact ⟨Γ,k,rfl⟩
  refine ⟨p,?_⟩
  have f : (checkSheet p).book = x.book := e
  change Sheet.mk x.ht x.pay x.off (checkSheet p).book (checkSheet p).few = x
  congr

theorem refines_iff (p q : Cond A) : Refines (checkSheet p) (checkSheet q) () ↔ p ≤ q := by
  constructor
  · intro h
    refine Cond.Ext.mk h.ht h.pay ?_
    intro Γ m
    obtain ⟨_,_,_,⟨Δ,n,rfl⟩,w⟩ := h.promises (checkScroll Γ)
      (mem_image_of_mem _ m) () le_rfl
    exact (checkScroll_inj A (same_iff.mp w)) ▸ n
  · intro h
    refine ⟨h.ht,h.same,?_⟩
    rintro _ ⟨Γ,m,rfl⟩ _ _
    exact ⟨(),le_rfl,_,mem_image_of_mem checkScroll (h.sub m),Same.refl _ _⟩

theorem checkSheet_inj (A : Ground) : Function.Injective (checkSheet (A := A)) := by
  intro p q e
  exact le_antisymm ((refines_iff p q).mp (by rw [e]; exact Refines.refl _ _))
    ((refines_iff q p).mp (by rw [e]; exact Refines.refl _ _))

end OmegaAD.CS
