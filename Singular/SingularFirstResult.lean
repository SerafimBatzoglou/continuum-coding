import SingularFirstFinite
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
open SingularProduct.Moving.Bound (onto)
variable {P Q : Type} [Preorder P] [Preorder Q] {μ : Cardinal.{0}}
    {p : P} {β γ : Ordinal.{0}}

open SingularProduct.Moving
open Fol

def Initial (P : Type) [Preorder P] [Nonempty P] (κ : Cardinal.{0}) :=
  evalF (P := P) (DVec.cons (ground P κ.ord) DVec.nil) firstF = ⊤

def Over (κ : Cardinal.{0}) (s : κ.IsSingular) (P : Type) [Preorder P] [Nonempty P] :=
  ∃ T : SingularProduct.Moving.Table κ, Sound T ∧ Chosen s T ∧
    Relative (baseProjection P) ∧ EqualValues (baseProjection P) ∧
    (∀ x : Value P, ∃ y, BooleanTest.pull (baseProjection P) y = x) ∧
    ∃ _ne : Nonempty (Base P), ∃ S : Scale κ, #(Base P) < S.width 0 ∧
    ∃ w : Wiring κ (Base P) (Columns κ), Factor S T (separated P) w ∧
      BooleanOrders.Witness S T w ∧ Final (Stage S T w) κ

theorem over [Nonempty P] (L : Singular.LocalGround κ) (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀)
    (d : Published κ) (sm : #P < κ) (h : FirstLimit P κ) : Over κ s P := by
  obtain ⟨T,g,b,_,all⟩ := BooleanOrders.uniformLocal.2 κ L s c d
  obtain ⟨a,e,o,n,S,k,w,r,t⟩ := all P inferInstance inferInstance sm
  exact ⟨T,g,b,a,e,o,n,S,k,w,r,t,finish L (c.symm.trans_lt s.cof_ord_lt)
    (separated P) r t.ready (descend h)⟩

theorem initial [Nonempty P] (L : SingularHeight.InL) (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀)
    (d : Published κ) (sm : #P < κ) (h : Initial P κ) : Over κ s P := by
  rw [Initial,firstEq] at h
  exact over (LocalGround.ofL L) s c d sm (firstLimit h)

theorem fixed :
    (Holds K →
      (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = Order.succ K) ∧
      Ordering.Both (aleph0_le_aleph Ordinal.omega0)) ∧
    (SingularHeight.InL → Published K → ∀ P : Type, ∀ _ord : Preorder P, ∀ _ne : Nonempty P,
      #P < K → Over K isSingular_aleph_omega0 P) :=
  ⟨consequences isSingular_aleph_omega0 (fixedCof.symm.trans_lt isSingular_aleph_omega0.cof_ord_lt),
    fun L d P _ _ sm => over (LocalGround.ofL L) isSingular_aleph_omega0 fixedCof d sm (fixedLimit P)⟩


end Singular.Wide.First
end
