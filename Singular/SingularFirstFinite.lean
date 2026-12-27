import SingularFirstFinish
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

open Ordinal
open FiniteHeight (base)

theorem finiteGap (o : Ordinal.omega0 < β) (p : P)
    (n : ℕ) (m : β ≤ (base n).ord) : ∃ μ, Ceiling β μ p := by
  induction n with
  | zero =>
    rw [FiniteHeight.base0,ord_aleph0] at m
    exact (o.not_ge m).elim
  | succ n ih =>
    rcases le_or_gt β (base n).ord with k|k
    · exact ih k
    refine ⟨base n,groundCeiling (aleph0_le_aleph _) k (fun γ l => ?_) p⟩
    rw [← FiniteHeight.succ] at m
    exact Order.lt_succ_iff.mp (lt_ord.mp (l.trans_le m))

theorem fixedLimit (P : Type) [Preorder P] : FirstLimit P K := by
  intro β o k p
  have m := lt_ord.mp k
  rw [show K = _ from aleph_limit isSuccLimit_omega0,lt_ciSup_iff' Cardinal.bddAbove_of_small] at m
  obtain ⟨⟨j,l⟩,h⟩ := m
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  exact ⟨p,le_rfl,finiteGap o p n (lt_ord.mpr h).le⟩

theorem fixedCof : K.ord.cof = ℵ₀ := by
  rw [show K.ord = ω_ ω from ord_aleph _,cof_omega isSuccLimit_omega0,cof_omega0]


end Singular.Wide.First
end
