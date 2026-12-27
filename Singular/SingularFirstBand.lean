import SingularFirstResult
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
variable {δ : Ordinal.{0}}

def step (δ : Ordinal.{0}) (n : ℕ) := aleph (δ + n)
def band (δ : Ordinal.{0}) := aleph (δ + ω)

theorem zeroStep (δ : Ordinal.{0}) : step δ 0 = aleph δ := by simp [step]
theorem nextStep (δ : Ordinal.{0}) (n : ℕ) :
    step δ (n+1) = Order.succ (step δ n) := by
  simp only [step,succ_aleph,Nat.cast_add,Nat.cast_one,add_assoc]

theorem stepLt (δ : Ordinal.{0}) (n : ℕ) : step δ n < band δ :=
  aleph_lt_aleph.mpr (add_lt_add_right (natCast_lt_omega0 n) _)

theorem baseLt (δ : Ordinal.{0}) : aleph δ < band δ :=
  (zeroStep δ).symm.trans_lt (stepLt _ _)

theorem bandCof (δ : Ordinal.{0}) : (band δ).ord.cof = ℵ₀ := by
  rw [band,ord_aleph,cof_omega (isSuccLimit_add _ isSuccLimit_omega0),
    cof_add _ omega0_ne_zero,cof_omega0]

theorem bandSing (δ : Ordinal.{0}) : (band δ).IsSingular := by
  rw [band,isSingular_aleph_iff,cof_add _ omega0_ne_zero,cof_omega0]
  exact ⟨isSuccLimit_add _ isSuccLimit_omega0,(aleph0_le_aleph δ).trans_lt (baseLt δ)⟩

theorem reaches (l : μ < band δ) : ∃ n, μ < step δ n := by
  rw [band,aleph_limit (isSuccLimit_add _ isSuccLimit_omega0),
    lt_ciSup_iff' Cardinal.bddAbove_of_small] at l
  obtain ⟨⟨i,h⟩,m⟩ := l
  obtain ⟨a,u,v⟩ := (Ordinal.lt_add_iff omega0_ne_zero).mp h
  obtain ⟨n,rfl⟩ := lt_omega0.mp u
  exact ⟨n,m.trans_le (aleph_le_aleph.mpr v)⟩

theorem manyRegular (sm : #P < κ) (s : κ.IsSingular) (big : ℵ₀ < κ) : High P κ := by
  intro γ l
  let a := max (max #P ℵ₀) γ.card
  have k : a < κ := max_lt (max_lt sm big) (lt_ord.mp l)
  have i : ℵ₀ ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have j : #P ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨_,SingularProduct.Moving.succ_lt s k,
    lt_ord.mpr ((le_max_right _ _).trans_lt (Order.lt_succ _)),?_⟩
  exact SingularProduct.larger ⟨isRegular_succ i,i.trans_lt (Order.lt_succ _)⟩
    (j.trans_lt (Order.lt_succ _))


end Singular.Wide.First
end
