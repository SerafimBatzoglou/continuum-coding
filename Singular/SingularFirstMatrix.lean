import SingularFirstSentence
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

def Ceiling (β : Ordinal.{0}) (μ : Cardinal.{0}) (p : P) :=
  ℵ₀ ≤ μ ∧ μ.ord < β ∧ ∀ γ < β, γ = 0 ∨ onto μ.ord γ p

def FirstLimit (P : Type) [Preorder P] (κ : Cardinal.{0}) :=
  ∀ β : Ordinal.{0}, Ordinal.omega0 < β → β < κ.ord →
    ∀ p : P, ∃ q ≤ p, ∃ μ, Ceiling β μ q

theorem pullLimit {π : Projection P Q} (d : Relative π) (a : FirstLimit Q κ) :
    FirstLimit P κ := by
  intro β o l p
  obtain ⟨q,k,μ,i,t,h⟩ := a β o l (π.proj p)
  obtain ⟨r,m,n⟩ := π.lift p q k
  refine ⟨r,m,μ,i,t,fun γ g => (h γ g).imp_right (fun u => ?_)⟩
  exact ((d _ _ _).1).mpr (SingularProduct.Moving.Bound.weaken n u)

variable [Nonempty P]

theorem injectName (inf : ℵ₀ ≤ κ) (h : μ ≤ κ) (g : γ.card ≤ κ)
    (a : onto μ.ord γ p) :
    ∃ f : Candidates κ P, (inj (ground P γ) (ground P μ.ord) f.val).atCond p := by
  obtain ⟨f,fn,hit⟩ := a
  let I := Continuum.Index μ × γ.ToType
  let F := bSet.mk I (fun i => bSet.pair (below P γ i.2) (slot P i.1))
    (fun i => f i.1 i.2)
  have size : #I ≤ κ := by
    simp only [I,mk_prod,Cardinal.lift_id,mk_toType,card_ord]
    exact (mul_le_mul' h g).trans_eq (mul_eq_self inf)
  have pack : Packed κ F := by
    apply Packed.of_members inf
    · exact size
    intro i
    exact Packed.pair inf
      (Packed.ground_packed inf _ ((Ordinal.card_le_card i.2.toOrd.property.le).trans g))
      (Packed.ground_packed inf _ (((Ordinal.card_le_card i.1.toOrd.property.le).trans_eq
        (card_ord _)).trans h))
  refine ⟨⟨F,pack⟩,(cover_iff ..).mpr ⟨?_,?_⟩⟩
  · intro x q l m r k
    rw [ground_eq] at m
    obtain ⟨v,d,j,e⟩ := (family_mem ..).mp m r k
    obtain ⟨u,t,i,y,n,rfl⟩ := hit j v (d.trans (k.trans l))
    exact ⟨u,t.trans d,i,mem_subst (pair_of_eq (eq_flip (Value.down _ t e)) (eq_refl _ _))
      (eq_refl _ _) (entry_mem F (i,j) n)⟩
  · intro x y i q l _ _ mx my
    apply Value.regular
    intro r k
    obtain ⟨s,d,⟨j,b⟩,u,e⟩ := (raw_member ..).mp mx r k
    obtain ⟨t,w,⟨j',b'⟩,v,a⟩ := (raw_member ..).mp my s (d.trans k)
    have eq : j = j' := (slot_eq (SmallName.pair_eq e).2).symm.trans
      (slot_eq (SmallName.pair_eq a).2)
    subst j'
    have same : b = b' := fn.single t (w.trans (d.trans (k.trans l))) j b b'
      ((f j b).down w u) v
    subst b'
    exact ⟨t,w.trans d,eq_trans (Value.down _ w (SmallName.pair_eq e).1)
      (eq_flip (SmallName.pair_eq a).1)⟩

end Singular.Wide.First
end
