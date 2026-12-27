import SingularFirstChoice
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

variable [Nonempty P]

theorem extract (o : Ordinal.omega0 < β)
    (g : (boundedValue (ground P β)).atCond p) :
    ∃ q ≤ p, ∃ μ, Ceiling β μ q := by
  obtain ⟨t,m,w,b⟩ := (some_at ..).mp g p le_rfl
  rw [bounded,truth_exists] at b
  obtain ⟨r,k,x,v,z⟩ := (some_at ..).mp b t le_rfl
  obtain ⟨u,d,η,l,e⟩ := (mem_ground ..).mp v r le_rfl
  have ls : (lists (ground P β) x w).atCond r := by
    change (truth (Language.Matrix.listOf (some false) none (some true))
      (add (Param.pair (ground P β) w) x)).atCond r at z
    rw [list_truth] at z
    exact z
  let μ := max ℵ₀ η.card
  have lt : μ.ord < β := by
    unfold μ
    rcases max_choice ℵ₀ η.card with h|h
    · rwa [h,ord_aleph0]
    rw [h]
    exact (le_of_not_gt fun h => (lt_irrefl _ (lt_ord.mp h))).trans_lt l
  refine ⟨u,d.trans (k.trans m),μ,le_max_left _ _,lt,fun γ j => ?_⟩
  by_cases h : γ = 0
  · exact Or.inl h
  have n := pos_of_ne_zero h
  obtain ⟨f,a⟩ := listChoice ls j
  exact Or.inr (extendOnto n (le_max_right _ _)
    (ontoOfInj n (inj_subst (eq_refl _ _) e (Value.down _ d a))))

theorem firstLimit (h : firstValue (ground P κ.ord) = ⊤) : FirstLimit P κ := by
  intro β o k p
  have t : (firstValue (ground P κ.ord)).atCond p := by rw [h]; trivial
  have neg := (imp_at ..).mp ((all_at ..).mp t.2 (ground P β)) p le_rfl (mem_lt k p)
  obtain ⟨q,l,a|a⟩ := Value.casesAt (boundedValue (ground P β)) p
  · obtain ⟨r,d,y⟩ := extract o a
    exact ⟨r,d.trans l,y⟩
  exact (neg _ l ⟨(Internal.ordinal_iff ..).mpr (ground_ord _ _),
    mem_subst (eq_flip (omegaEq _)) (eq_refl _ _) (mem_lt o _),a⟩).elim


end Singular.Wide.First
end
