import OmegaAD.Powers

/-! Each statement is made in the ground of that step. In particular
the second target cardinal is recomputed after the first adjustment. -/
noncomputable section
namespace OmegaAD.Prepare
open Continuum Cardinal Preparation Neutral.Adjust
open Moore.Common (powerSetSize)
variable {P : Type} [Preorder P] {κ δ : Cardinal.{0}}

structure Below (P : Type) [Preorder P] (δ : Cardinal.{0}) : Prop where
  size : SmallAt P δ
  regular : StationaryName.RegularIn δ P
  powers : ∀ X : Type, #X < δ → #(X → Value P) < δ

theorem stays (h : δ.IsInaccessible) (k : #P < δ) : Below P δ := by
  have room : Neutral.Long.Weak.Room δ :=
    ⟨(Moore.Iteration.Ground.Prepared.of_inaccessible h).large,h.isStrongPrelimit⟩
  exact ⟨smallAt k h,Moore.Iteration.reg_of_cc h.isRegular h.aleph0_lt le_rfl
    (Neutral.Long.Weak.small_chain k),(room.stays k).few⟩

theorem step_small (d : δ.IsInaccessible) (k : κ < δ) : #(Stage κ) < δ := by
  have r : Neutral.Long.Weak.Room δ :=
    ⟨(Moore.Iteration.Ground.Prepared.of_inaccessible d).large,d.isStrongPrelimit⟩
  exact MapTo.small_poset r (r.next k) (r.sets ((mk_ord_toType _).trans_lt k))

structure Adjusted (κ : Cardinal.{0}) : Prop where
  step : Step (Stage κ) κ
  power : powerSetSize (Stage κ) κ (next κ) = ⊤
  large : Retained (Stage κ)
  stays : ∀ δ, δ.IsInaccessible → Below (Stage κ) δ

theorem adjust (inf : ℵ₀ ≤ κ) (l : κ ≤ ℵ₁) : Adjusted κ := by
  have size (δ : Cardinal.{0}) (d : δ.IsInaccessible) := step_small d (l.trans_lt (omega_lt d))
  have a := adjustment inf
  exact ⟨a,Model.old_power a.raises (Order.succ_le_iff.mpr (cantor _)),retained size,
    fun δ d => stays d (size δ d)⟩

abbrev Second := Stage ℵ₁
abbrev CH := (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁
abbrev GCH1 := (2 ^ ℵ₁ : Cardinal.{0}) = ℵ_ 2

theorem first : Adjusted ℵ₀ ∧ ShortClosed ℵ₁ Begin ∧ Preserved Begin ℵ₁ ∧
    powerSetSize Begin ℵ₀ ℵ₁ = ⊤ :=
  ⟨adjust le_rfl aleph0_lt_aleph_one.le,beginCH⟩

theorem second (ch : CH) : Adjusted ℵ₁ ∧ powerSetSize Second ℵ₀ ℵ₁ = ⊤ ∧
    powerSetSize Second ℵ₁ (ℵ_ 2) = ⊤ ∧ Decides Second (ℵ_ 2) := by
  have s := adjust aleph0_lt_aleph_one.le le_rfl
  have eq : next ℵ₁ = (ℵ_ 2 : Cardinal.{0}) := by simp [next,one_add_one_eq_two]
  have e : Enumerates Second ℵ₀ ℵ₁ := Enumerates.keep (height aleph0_lt_aleph_one.le)
    s.step.closed (aleph0_lt_aleph_one.trans (Order.lt_succ _)) ch
  exact ⟨s,Moore.Common.ch_value e,eq ▸ s.power,eq ▸ s.step.subset⟩

end OmegaAD.Prepare
