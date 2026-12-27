import SingularFirstExtract
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.First
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open SmallName Internal Value
open FiniteHeight.Template.Boolean (inj inj_subst inj_witness lists list_truth)
open SingularProduct.Moving (Relative)
open Fol
open SingularProduct.Moving.Bound (onto)
variable {P Q : Type} [Preorder P] [Preorder Q] {μ : Cardinal.{0}}
    {p : P} {β γ : Ordinal.{0}}

open SingularProduct.Moving

theorem descend (h : FirstLimit P κ) : FirstLimit (Base P) κ := by
  rintro β o k ⟨_,p,rfl⟩
  obtain ⟨q,d,ν,i,t,u⟩ := h β o k p
  exact ⟨(baseProjection P).proj q,(baseProjection P).mono d,ν,i,t,fun γ j =>
    (u γ j).imp_right ((sameBase P).1 _ _ _).1.mp⟩

variable {S : Scale κ} {T : SingularProduct.Moving.Table κ} {w : Wiring κ Q (Columns κ)}

def Final (P : Type) [Preorder P] (κ : Cardinal.{0}) :=
  ∀ _ne : Nonempty P,
  (∀ x : Obj P, firstValue x = (x =ᴮ ground P κ.ord)) ∧
  truth psi.relative (fun _ => SmallName.domain κ P) = ⊤ ∧
  boolean_realize_sentence (_root_.V (Value P)) closed = ⊤

theorem finish [Nonempty Q] (L : Singular.LocalGround κ) (big : ℵ₀ < κ)
    (d : Sep Q) (j : Factor S T d w) (r : Param.Ready S T w)
    (h : FirstLimit Q κ) : Final (Stage S T w) κ := by
  intro ne
  obtain ⟨_,_,b⟩ := j
  have fl := pullLimit b.relative h
  have hh := high r.order r.small
  have cap := Fresh.capacity r.order r.small
  have t := force S.infκ cap fl (Tickets.supply r.sep L r.order r.small r.reads)
  exact ⟨identify fl hh big,t,(closedEq fl hh big cap).trans t⟩


end Singular.Wide.First
end
