module

public import Continuum.CountableForcing
public import Continuum.Renumber

/-! # Size bounds for the two splitting forcings, including empty S -/

@[expose] public section
namespace Continuum.Size
open Set Cardinal Ordinal

variable {X : Type}

theorem aleph12 : (ℵ₁ : Cardinal.{0}) ≤ ℵ_ 2 :=
  (aleph_lt_aleph.mpr (show (1 : Ordinal.{0}) < 2 from one_lt_two)).le

theorem succ_one : Order.succ (ℵ₁ : Cardinal.{0}) = ℵ_ 2 := by
  rw [succ_aleph, one_add_one_eq_two]

theorem small_countable_sets (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (size : #X ≤ ℵ_ 2) : #{s : Set X // s.Countable} ≤ ℵ_ 2 := by
  have reg : (ℵ_ 2 : Cardinal.{0}).IsRegular :=
    succ_one ▸ isRegular_succ aleph0_lt_aleph_one.le
  have few : Delta.FewRoots ℵ₁ X := by
    rw [← succ_aleph0]
    apply Delta.successor_roots le_rfl
    rw [succ_aleph0, ← ch, ← power_mul, mul_eq_self le_rfl]
  obtain ⟨e⟩ : Nonempty (X ↪ Kappa) := (le_def _ _).mp (size.trans_eq (mk_ord_toType _).symm)
  let init (k : Kappa) := e ⁻¹' Iio k
  have bound (k) : #(init k) ≤ ℵ₁ := by
    refine (mk_preimage_of_injective e (Iio k) e.injective).trans ?_
    have lt := typein_lt_type (LT.lt : Kappa → Kappa → Prop) k
    unfold Kappa at lt
    rw [type_toType, Cardinal.lt_ord, card_typein] at lt
    exact Order.lt_succ_iff.mp (lt.trans_eq succ_one.symm)
  let F (k : Kappa) := range (fun s : Delta.Roots ℵ₁ (init k) => s.val)
  have cap : #(⋃ k, F k) ≤ ℵ_ 2 :=
    Delta.union_bound (aleph0_le_aleph _) (mk_ord_toType _).le
      (fun k => mk_range_le.trans ((few _ (bound k)).trans aleph12))
  have sub : {s : Set X | s.Countable} ⊆ ⋃ k, F k := by
    intro s hs
    have small := mk_le_aleph0_iff.mpr (countable_coe_iff.mpr hs)
    have ncf : ¬ IsCofinal (e '' s) := by
      intro h
      have le := (Order.cof_le h).trans (mk_image_le.trans small)
      unfold Kappa at le
      rw [Ordinal.cof_toType, reg.cof_ord] at le
      exact (aleph0_lt_aleph_one.trans_le aleph12).not_ge le
    unfold IsCofinal at ncf
    push Not at ncf
    obtain ⟨k, hk⟩ := ncf
    have hsk : s ⊆ init k := fun x hx => hk _ (mem_image_of_mem e hx)
    exact mem_iUnion.mpr ⟨k, ⟨s, hsk, small.trans_lt aleph0_lt_aleph_one⟩, rfl⟩
  exact (mk_le_mk_of_subset sub).trans cap

theorem prod {Y : Type} (x : #X ≤ ℵ_ 2) (y : #Y ≤ ℵ_ 2) : #(X × Y) ≤ ℵ_ 2 := by
  rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' x y).trans_eq (mul_eq_self (aleph0_le_aleph _))

theorem vertices (S : Set Mu) : #(S × Kappa) ≤ ℵ_ 2 :=
  prod ((mk_subtype_le _).trans ((mk_ord_toType _).le.trans aleph12)) (mk_ord_toType _).le

theorem countable_forcing (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (size : #X ≤ ℵ_ 2) :
    #(A X) ≤ ℵ_ 2 := by
  let graph (p : A X) : {s : Set (X × Mu) // s.Countable} :=
    ⟨_, p.small.image (fun x => (x,p.val x))⟩
  have inj : Function.Injective graph := by
    intro p q eq
    have h (x) (v : Mu) : (x ∈ p.dom ∧ p.val x = v) ↔ (x ∈ q.dom ∧ q.val x = v) := by
      have he := Set.ext_iff.mp (congrArg Subtype.val eq) (x,v)
      simpa [graph] using he
    apply le_antisymm
    · exact ⟨fun x hx => ((h x _).mpr ⟨hx,rfl⟩).1, fun x hx => ((h x _).mpr ⟨hx,rfl⟩).2⟩
    · exact ⟨fun x hx => ((h x _).mp ⟨hx,rfl⟩).1, fun x hx => ((h x _).mp ⟨hx,rfl⟩).2⟩
  exact (mk_le_of_injective inj).trans
    (small_countable_sets ch (prod size ((mk_ord_toType _).le.trans aleph12)))

theorem splitting (S : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    #(A ((S × Kappa) × Mu)) ≤ ℵ_ 2 :=
  countable_forcing ch (prod (vertices S) ((mk_ord_toType _).le.trans aleph12))

theorem finite_forcing {S : Set Mu} (L : Set (S × Kappa) → RealCode) :
    #(Q L) ≤ ℵ_ 2 := by
  have le := vertices S
  obtain ⟨e⟩ : Nonempty ((S × Kappa) ↪ Kappa) :=
    (Cardinal.le_def _ _).mp (le.trans_eq (mk_ord_toType _).symm)
  have inj : Function.Injective (Q.push (l := L) (fun _ => ∅) e) := by
    intro p q h
    simpa using congrArg (Q.pull L e) h
  let _ : Infinite Kappa := aleph0_le_mk_iff.mp
    ((aleph0_le_aleph 2).trans_eq (mk_ord_toType _).symm)
  exact (mk_le_of_injective inj).trans (Q.size.trans_eq (mk_ord_toType _))

end Continuum.Size
