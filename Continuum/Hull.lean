module

public import Continuum.Existential

/-!
# Small transitive covers at arbitrary heights

The definition by covers also works for singular χ. At a successor of
an infinite κ we prove agreement with hereditary cardinality ≤ κ.
-/

@[expose] public section
namespace Continuum.Height
open Cardinal

def At (χ : Cardinal.{0}) (x : ZFSet.{0}) : Prop :=
  ∃ z : ZFSet.{0}, z.IsTransitive ∧ z.card < χ ∧ x ∈ z

abbrev H (χ : Cardinal.{0}) := {x // At χ x}

theorem down {χ : Cardinal.{0}} {x y : ZFSet.{0}} (hx : At χ x) (hy : y ∈ x) : At χ y := by
  obtain ⟨z,t,h,hx⟩ := hx
  exact ⟨z,t,h,t x hx hy⟩

theorem mono {κ χ : Cardinal.{0}} (le : κ ≤ χ) {x} (h : At κ x) : At χ x :=
  let ⟨z,t,l,hx⟩ := h
  ⟨z,t,lt_of_lt_of_le l le,hx⟩

abbrev Idx (x : ZFSet.{0}) := Shrink.{0} x
noncomputable def enum (x : ZFSet.{0}) : Idx x ≃ x := (equivShrink x).symm

theorem union_small {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    {D : Type} (z : D → ZFSet.{0}) (hD : #D ≤ κ) (hz : ∀ d, (z d).card ≤ κ) :
    ∃ u : ZFSet.{0}, u.card ≤ κ ∧ ∀ y, y ∈ u ↔ ∃ d, y ∈ z d := by
  let f := fun w : Σ d, Idx (z d) => (enum (z w.1) w.2).val
  have size : #(Σ d, Idx (z d)) ≤ κ := by
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => κ) hz).trans ?_
    rw [sum_const,lift_id,lift_id]
    exact (mul_le_mul_left hD κ).trans_eq (mul_eq_self inf)
  have h := ZFSet.lift_card_range_le (f := f)
  simp only [lift_id] at h
  refine ⟨ZFSet.range f,h.trans size,fun y => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨d,i⟩,rfl⟩
    exact ⟨d,(enum (z d) i).property⟩
  · rintro ⟨d,h⟩
    exact ⟨⟨d,(enum (z d)).symm ⟨y,h⟩⟩,congrArg Subtype.val ((enum _).apply_symm_apply _)⟩

theorem cover {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (x : ZFSet.{0})
    (h : x.Hereditarily (fun y => y.card ≤ κ)) : At (Order.succ κ) x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    have each (i : Idx x) := ih _ (enum x i).property (h.mem (enum x i).property)
    unfold At at each
    choose z trans bound inside using each
    obtain ⟨u,size,mem⟩ := union_small inf z h.self (fun d => Order.lt_succ_iff.mp (bound d))
    refine ⟨insert x u,?_,Order.lt_succ_iff.mpr
      (ZFSet.card_insert_le.trans ((add_le_add_left size 1).trans_eq (add_one_eq inf))),
      ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩
    intro y hy b hb
    apply ZFSet.mem_insert_iff.mpr
    right
    apply (mem b).mpr
    rcases ZFSet.mem_insert_iff.mp hy with rfl | hu
    · obtain ⟨i,hi⟩ := (enum y).surjective ⟨b,hb⟩
      exact ⟨i,by simpa [hi] using inside i⟩
    · obtain ⟨i,hy⟩ := (mem y).mp hu
      exact ⟨i,trans i y hy hb⟩

theorem inside {κ : Cardinal.{0}} {z : ZFSet.{0}} (t : z.IsTransitive)
    (hz : z.card ≤ κ) (x : ZFSet.{0}) (hx : x ⊆ z) :
    x.Hereditarily (fun y => y.card ≤ κ) := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    exact ZFSet.hereditarily_iff.mpr ⟨(ZFSet.card_mono hx).trans hz,
      fun y hy => ih y hy (t y (hx hy))⟩

theorem at_succ {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (x : ZFSet.{0}) :
    At (Order.succ κ) x ↔ x.Hereditarily (fun y => y.card ≤ κ) := by
  refine ⟨?_,cover inf x⟩
  rintro ⟨z,t,h,hx⟩
  exact inside t (Order.lt_succ_iff.mp h) x (t x hx)

theorem at_three (x : ZFSet.{0}) : At (ℵ_ 3) x ↔ Hereditary.InH x := by
  rw [← Hereditary.succ_two]
  exact at_succ (aleph0_le_aleph _) x

end Continuum.Height
