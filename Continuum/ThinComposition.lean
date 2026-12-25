import Continuum.GroveFusion

/-! # Composing dense pairwise thinning by restricting the first coordinate -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
variable {P R : Type} [Preorder P] [Preorder R] {κ τ : Cardinal.{0}} {I : Type}
    {p q : P} {a c d : R} {U : Set R}

open Iteration.Prescribe (compose)
variable {S : Type} [Preorder S] {π : Projection R P} {σ : Projection S R}

def Restricts (σ : Projection S R) := ∀ x r, r ≤ σ.proj x →
  ∃ y ≤ x, σ.proj y = r ∧ ∀ z ≤ x, σ.proj z ≤ r → z ≤ y

theorem ThinDense.comp (base : ThinDense π κ) (next : ThinDense σ κ) (h : Restricts σ) :
    ThinDense (compose σ π) κ := by
  obtain ⟨A,a,f⟩ := base
  obtain ⟨B,b,g⟩ := next
  let C := {y | σ.proj y ∈ A ∧ ∃ x ∈ B, y ≤ x ∧ ∀ z ≤ x, σ.proj z ≤ σ.proj y → z ≤ y}
  refine ⟨C,?_,?_⟩
  · intro x
    obtain ⟨v,m,l⟩ := b x
    obtain ⟨r,u,k⟩ := a (σ.proj v)
    obtain ⟨y,d,e,t⟩ := h v r k
    exact ⟨y,⟨e.symm ▸ u,v,m,d,fun z w o => t z w (o.trans e.le)⟩,d.trans l⟩
  intro I x m big
  choose y v l k using fun i => (m i).2
  obtain ⟨T,t,w⟩ := g y v big
  obtain ⟨U,u,d⟩ := f (fun i : T => σ.proj (x i.val)) (fun i => (m i.val).1) t
  refine ⟨Subtype.val '' U,by rwa [mk_image_eq Subtype.val_injective],?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ p si sj
  obtain ⟨r,e,o,rp⟩ := d i hi j hj p si sj
  obtain ⟨z,s,b,c⟩ := w _ i.property _ j.property r
    (e.trans (σ.mono (l _))) (o.trans (σ.mono (l _)))
  exact ⟨z,k _ z s (c.trans e),k _ z b (c.trans o),(π.mono c).trans rp⟩

open TableOrder

theorem sheet_restricts {μ : Cardinal.{0}} {E : Books κ μ P}
    {D : Address κ μ → Value P} [Nonempty P] : Restricts (Sheet.prior E D) := by
  intro x p l
  exact ⟨_,x.move_le p l,rfl,fun y d k => ⟨k,d.supp,d.height,d.rows,d.ends⟩⟩

theorem stage_restricts {θ : Cardinal.{0}} : Restricts (Grove.Stage.prior P θ κ I) := by
  intro x p l
  exact ⟨_,x.move_le p l,rfl,fun y d k => ⟨k,d.height,d.supp,d.same⟩⟩

end Continuum.Preparation.Batch
end
