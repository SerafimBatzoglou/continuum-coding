import Continuum.ModelTransfer
import Flypitch4.Zfc

/-! # Membership and transitivity in a Boolean extension -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

theorem raw_member (x y : Obj P) (p : P) :
    (x ∈ᴮ y).atCond p ↔ dense p (fun r =>
      ∃ j : y.type, (y.bval j).atCond r ∧ (x =ᴮ y.func j).atCond r) := by
  rw [mem_unfold,some_at]
  rfl

theorem family_mem {I : Type} (x : Obj P) (y : I → Obj P) (p : P) :
    (x ∈ᴮ family y).atCond p ↔ dense p (fun r => ∃ i, (x =ᴮ y i).atCond r) := by
  rw [raw_member]
  exact forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => exists_congr fun _ => and_iff_right trivial

theorem entry_mem (x : Obj P) (i : x.type) (h : (x.bval i).atCond p) :
    (x.func i ∈ᴮ x).atCond p :=
  (raw_member ..).mpr fun q le => ⟨q,le_rfl,i,(x.bval i).down le h,eq_refl _ _⟩

theorem family_entry {I : Type} (y : I → Obj P) (i : I) (p : P) :
    (y i ∈ᴮ family y).atCond p :=
  (family_mem ..).mpr fun q _ => ⟨q,le_rfl,i,eq_refl _ _⟩

theorem point_value {o t : Ordinal.{0}}
    (h : ((bSet.check (PSet.ordinalMk o) : Obj P) =ᴮ bSet.check (PSet.ordinalMk t)).atCond p) :
    o = t := by
  by_contra ne
  rw [check_bv_eq_bot_of_not_equiv (fun e => ne (PSet.eq_of_mk_equiv e))] at h
  exact h

def ground (P : Type) [Preorder P] [Nonempty P] (a : Ordinal.{0}) : Obj P :=
  bSet.check (PSet.ordinalMk a)

def slot (P : Type) [Preorder P] [Nonempty P] (i : Index κ) : Obj P :=
  ground P i.toOrd.val

theorem slot_eq {i j : Index κ} (h : (slot P i =ᴮ slot P j).atCond p) : i = j :=
  Ordinal.ToType.mk.symm.injective (Subtype.ext (point_value h))

theorem slots (κ : Cardinal.{0}) :
    ground P κ.ord = family (slot (κ := κ) P) := by
  unfold ground
  rw [PSet.ordinalMk_eq_def,bSet.check]
  rfl

def TransitiveAt (z : Obj P) (p : P) : Prop :=
  ∀ x y : Obj P, ∀ q ≤ p, (x ∈ᴮ z).atCond q → (y ∈ᴮ x).atCond q → (y ∈ᴮ z).atCond q

def CoveredAt (κ : Cardinal.{0}) (z f : Obj P) (p : P) : Prop :=
  (∀ x : Obj P, ∀ q ≤ p, (x ∈ᴮ z).atCond q →
    dense q (fun r => ∃ i : Index κ, (bSet.pair x (slot P i) ∈ᴮ f).atCond r)) ∧
  ∀ x y : Obj P, ∀ i : Index κ, ∀ q ≤ p, (x ∈ᴮ z).atCond q → (y ∈ᴮ z).atCond q →
    (bSet.pair x (slot P i) ∈ᴮ f).atCond q → (bSet.pair y (slot P i) ∈ᴮ f).atCond q →
      (x =ᴮ y).atCond q

def HereditaryAt (κ : Cardinal.{0}) (x : Obj P) (p : P) :=
  dense p fun q => ∃ z f : Obj P, (x ∈ᴮ z).atCond q ∧ TransitiveAt z q ∧ CoveredAt κ z f q

end Continuum.SmallName
end
