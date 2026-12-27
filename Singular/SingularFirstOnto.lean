import SingularFirstTruth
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

open BooleanTest.Game (pick_at left_at right_at)

theorem totalize (lt : 0 < γ)
    (f : β.ToType → γ.ToType → Value P)
    (single : ∀ q ≤ p, ∀ i x y, (f i x).atCond q → (f i y).atCond q → x = y)
    (onto : ∀ y, (⨆ i, f i y).atCond p) : SingularProduct.Moving.Bound.onto β γ p := by
  let d : γ.ToType := Ordinal.ToType.mk ⟨0,lt⟩
  let F (i : β.ToType) (y : γ.ToType) := f i y ⊔ ((⨆ x, f i x)ᶜ ⊓ Value.const P (y = d))
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro i
    apply Value.regular
    intro q _
    obtain ⟨r,k,h⟩ := Value.casesAt (⨆ x, f i x) q
    rcases h with h|h
    · obtain ⟨s,l,y,t⟩ := (some_at ..).mp h r le_rfl
      exact ⟨s,l.trans k,pick_at y (left_at t)⟩
    · exact ⟨r,k,pick_at d (right_at ⟨h,rfl⟩)⟩
  · intro q l i x y a b
    obtain ⟨r,k,u⟩ := a q le_rfl
    obtain ⟨s,j,v⟩ := b r k
    rcases u with u|u <;> rcases v with v|v
    · exact single _ (j.trans (k.trans l)) _ _ _ (Value.down _ j u) v
    · exact (v.1 s le_rfl (pick_at x (Value.down _ j u))).elim
    · exact (u.1 s j (pick_at y v)).elim
    · exact (show x = d from u.2).trans (show y = d from v.2).symm
  · intro y q l
    obtain ⟨r,k,i,h⟩ := (some_at ..).mp (onto y) q l
    exact ⟨r,k,i,y,left_at h,rfl⟩
theorem noOnto (r : SingularProduct.RegularIn μ P) (lt : β < μ.ord) :
    ¬onto β μ.ord p := by
  rintro ⟨f,fn,h⟩
  apply r β lt p f fn.total fn.single
  intro y
  apply (some_at ..).mpr
  intro t k
  obtain ⟨v,d,i,j,a,rfl⟩ := h y t k
  exact ⟨v,d,i,le_iSup (fun u : Set.Ici y => f i u.val) ⟨y,Set.mem_Ici.mpr le_rfl⟩ v a⟩

variable [Nonempty P]
theorem ontoOfInj (lt : 0 < γ) {g : Obj P}
    (h : (inj (ground P γ) (ground P β) g).atCond p) : onto β γ p := by
  let f (i : β.ToType) (j : γ.ToType) :=
    bSet.pair (below P γ j) (below P β i) ∈ᴮ g
  have t := h.2
  simp only [functional,distinct,all_at,_root_.imp,imp_at,inf_at,and_imp] at t
  refine totalize lt f ?_ ?_
  · intro q l i x y a b
    have e := t (below P γ x) (below P γ y) (below P β i) q l
      (mem_lt i.toOrd.property q) q le_rfl (mem_lt x.toOrd.property q)
      (mem_lt y.toOrd.property q) a b
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext (point_value e))
  intro j
  apply (some_at ..).mpr
  intro q l
  have v := (imp_at ..).mp ((all_at ..).mp h.1 (below P γ j)) q l (mem_lt j.toOrd.property q)
  obtain ⟨s,d,x,m,a⟩ := (some_at ..).mp v q le_rfl
  rw [ground_eq] at m
  obtain ⟨u,k,i,e⟩ := (family_mem ..).mp m s le_rfl
  exact ⟨u,k.trans d,i,mem_subst (pair_of_eq (eq_refl _ _) e)
    (eq_refl _ _) (Value.down _ k a)⟩

end Singular.Wide.First
end
