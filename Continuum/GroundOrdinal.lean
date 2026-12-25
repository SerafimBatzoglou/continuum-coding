import Continuum.CountBound
import Flypitch4.Zfc

/-! # Membership, transitivity and size of ground ordinals in the Boolean model -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

namespace Internal
variable {a b : Ordinal.{0}}

def below (P : Type) [Preorder P] [Nonempty P] (a : Ordinal.{0}) (i : a.ToType) :=
  ground P i.toOrd.val

theorem ground_eq (P : Type) [Preorder P] [Nonempty P] (a : Ordinal.{0}) :
    ground P a = family (below P a) := by
  unfold ground
  rw [PSet.ordinalMk_eq_def,bSet.check]
  rfl

theorem mem_ground (x : Obj P) (a : Ordinal.{0}) (p : P) :
    (x ∈ᴮ ground P a).atCond p ↔ dense p fun q =>
      ∃ b < a, (x =ᴮ ground P b).atCond q := by
  rw [ground_eq,family_mem]
  constructor
  · intro h q qp
    obtain ⟨r,rq,i,e⟩ := h q qp
    exact ⟨r,rq,_,i.toOrd.property,e⟩
  · intro h q qp
    obtain ⟨r,rq,b,lt,e⟩ := h q qp
    refine ⟨r,rq,Ordinal.ToType.mk ⟨b,lt⟩,?_⟩
    simpa only [below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using e

theorem mem_lt (lt : b < a) (p : P) : (ground P b ∈ᴮ ground P a).atCond p :=
  (mem_ground ..).mpr fun q _ => ⟨q,le_rfl,b,lt,eq_refl _ _⟩

theorem lt_of_mem (mem : (ground P b ∈ᴮ ground P a).atCond p) : b < a := by
  obtain ⟨_,_,_,lt,eq⟩ := (mem_ground ..).mp mem p le_rfl
  exact (point_value eq).trans_lt lt

theorem ground_transitive (a : Ordinal.{0}) (p : P) : TransitiveAt (ground P a) p := by
  intro x y q _ hx hy
  apply (mem_ground ..).mpr
  intro r rq
  obtain ⟨s,sr,b,ba,ex⟩ := (mem_ground ..).mp hx r rq
  obtain ⟨t,ts,c,cb,ey⟩ := (mem_ground ..).mp
    (mem_subst (eq_refl _ _) ex ((y ∈ᴮ x).down (sr.trans rq) hy)) s le_rfl
  exact ⟨t,ts.trans sr,c,cb.trans ba,ey⟩

theorem ground_size (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (a : Ordinal.{0}) (p : P) :
    (ground P a ∈ᴮ domain κ P).atCond p ↔ a < (Order.succ κ).ord := by
  rw [domain_characterization inf cap]
  constructor
  · intro h
    obtain ⟨q,_,z,f,hz,tr,cv⟩ := h p le_rfl
    rw [← Ordinal.card_le_iff,← mk_toType]
    refine covered_bound inf cap cv (below P a)
      (fun i => tr _ _ q le_rfl hz (mem_lt i.toOrd.property q)) ?_
    intro i j _ _ e
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext (point_value e))
  · intro lt q _
    have bound : #(Order.succ a).ToType ≤ κ := by
      rw [mk_toType,Ordinal.card_le_iff]
      exact (isSuccLimit_ord (inf.trans (Order.le_succ κ))).succ_lt lt
    obtain ⟨f,hf⟩ := family_cover (below P (Order.succ a)) bound q
    rw [← ground_eq] at hf
    exact ⟨q,le_rfl,_,f,mem_lt (Order.lt_succ a) q,ground_transitive _ q,hf⟩

end Internal

end Continuum.SmallName
end
