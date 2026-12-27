import SingularFirstBand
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

variable [Nonempty P]
theorem noCeiling (l : (limitValue (ground P β)).atCond p)
    (h : Ceiling β μ p) : False := by
  have i : ℵ₀ ≤ β.card := by
    rw [← Ordinal.card_omega0]
    exact Ordinal.card_le_card (lt_of_mem (mem_subst (omegaEq _) (eq_refl _ _) l.2.1)).le
  obtain ⟨w,b⟩ := escape i le_rfl h
  exact l.2.2 p le_rfl ((le_iSup (fun v : Obj P =>
    truth (bounded false true) (Param.pair (ground P β) v)) w.val) p
      (b _ _ _ _ (eq_refl _ _) rfl))

theorem lowerBand (l : (limitValue (ground P β)).atCond p)
    (a : (aleph δ).ord < β) : (band δ).ord ≤ β := by
  have every (n : ℕ) : (step δ n).ord < β := by
    induction n with
    | zero => rwa [zeroStep]
    | succ n ih =>
      rw [nextStep]
      by_contra! h
      exact noCeiling l (groundCeiling (aleph0_le_aleph _) ih
        (fun _ m => Order.lt_succ_iff.mp (lt_ord.mp (m.trans_le h))) p)
  by_contra! l
  obtain ⟨n,j⟩ := reaches (lt_ord.mp l)
  exact (every n).not_ge (lt_ord.mpr j).le

theorem coordinate (h : (firstValue (ground P β)).atCond p)
    (b : #P ≤ aleph δ) (a : (aleph δ).ord < β) : β = (band δ).ord := by
  refine le_antisymm ?_ (lowerBand h.1 a)
  by_contra! l
  have d := (aleph0_le_aleph δ).trans_lt (baseLt δ)
  have r := manyRegular (b.trans_lt (baseLt δ)) (bandSing δ) d
  have neg := (imp_at ..).mp ((all_at ..).mp h.2 (ground P (band δ).ord)) p le_rfl (mem_lt l p)
  exact neg _ le_rfl (above r d p)

theorem height (h : (firstValue (ground P β)).atCond p) (sm : (#P).ord < β) :
    ∃ δ, aleph δ = max #P ℵ₀ ∧ β = (band δ).ord := by
  obtain ⟨δ,e⟩ := mem_range_aleph_iff.mpr (le_max_right #P ℵ₀)
  have o : (ℵ₀ : Cardinal.{0}).ord < β := by
    rw [ord_aleph0]
    exact lt_of_mem (mem_subst (omegaEq _) (eq_refl _ _) h.1.2.1)
  refine ⟨δ,e,coordinate h ((le_max_left _ _).trans_eq e.symm) ?_⟩
  rw [e]
  rcases max_choice #P ℵ₀ with j|j
  · rwa [j]
  rwa [j]


end Singular.Wide.First
end
