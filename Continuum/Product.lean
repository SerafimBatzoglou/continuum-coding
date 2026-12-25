module

public import Continuum.Knaster

/-! # Predensity with independent Cohen coordinates (Section 6.4) -/

@[expose] public section
namespace Continuum
open Cardinal Set
variable {τ : Cardinal.{0}} {I V P R : Type}

def Compatible [LE P] (p q : P) : Prop := ∃ w, w ≤ p ∧ w ≤ q

/-- Below a single condition every infinite subfamily is predense. -/
def Frequent [LE P] (q : I → P) (t : Set I) (base : P) : Prop :=
  ∀ u ⊆ t, u.Infinite → ∀ p ≤ base, ∃ i ∈ u, Compatible p (q i)

def Thins (τ : Cardinal.{0}) (P : Type) [LE P] : Prop :=
  ∀ {I : Type} (q : I → P), τ < #I →
    ∃ (t : Set I) (base : P), τ < #t ∧ (∀ i ∈ t, q i ≤ base) ∧ Frequent q t base

theorem Frequent.exceptions [LE P] {q : I → P} {t : Set I} {base p : P}
    (h : Frequent q t base) (le : p ≤ base) :
    {i | i ∈ t ∧ ¬ Compatible p (q i)}.Finite := by
  by_contra inf
  obtain ⟨i, ⟨_, bad⟩, good⟩ := h {i | i ∈ t ∧ ¬ Compatible p (q i)} (fun _ hi => hi.1) inf p le
  exact bad good

theorem Thins.prod [LE P] [LE R] (h : Thins τ P) (k : Thins τ R) :
    Thins τ (P × R) := by
  intro I q big
  obtain ⟨s, a, large, ha, freq⟩ := h (fun i => (q i).1) big
  obtain ⟨t, b, sz, hb, freq'⟩ := k (fun i : s => (q i.val).2) large
  refine ⟨Subtype.val '' t, (a, b), by rwa [mk_image_eq Subtype.val_injective], ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨ha _ i.property, hb i hi⟩
  · intro u sub inf p hp
    have bad₁ := freq.exceptions hp.1
    have bad₂ := (freq'.exceptions hp.2).image (Subtype.val : s → I)
    obtain ⟨i, hi, good⟩ := inf.exists_notMem_finite (bad₁.union bad₂)
    obtain ⟨j, hj, rfl⟩ := sub hi
    have one : Compatible p.1 (q j.val).1 := by
      by_contra no
      exact good (Or.inl ⟨j.property, no⟩)
    have two : Compatible p.2 (q j.val).2 := by
      by_contra no
      exact good (Or.inr ⟨j, ⟨hj, no⟩, rfl⟩)
    obtain ⟨x, hx, hx'⟩ := one
    obtain ⟨y, hy, hy'⟩ := two
    exact ⟨j.val, hi, (x,y), ⟨hx, hy⟩, ⟨hx', hy'⟩⟩

theorem Q.thins {L : Set V → RealCode} (reg : τ.IsRegular)
    (few : Delta.FewRoots τ V) : Thins τ (Q L) := by
  intro I q big
  obtain ⟨r,t,base,large,h⟩ := Q.uniformize reg few q big
  refine ⟨t,base,large,?_, fun _ hu inf => h.predense hu inf⟩
  intro i hi
  rw [← h.2 i hi]
  exact Q.le_restrict _ _

/-- Finite partial functions into a countable discrete alphabet. -/
@[ext] structure Cohen (V A : Type) where
  val : V → Option A
  fin : {v | val v ≠ none}.Finite

namespace Cohen
variable {A : Type}
def supp (p : Cohen V A) := {v | p.val v ≠ none}

instance : PartialOrder (Cohen V A) where
  le p q := ∀ v, v ∈ q.supp → p.val v = q.val v
  le_refl _ _ _ := rfl
  le_trans p q r h k v hv := (h v (by
    change q.val v ≠ none
    rw [k v hv]
    exact hv)).trans (k v hv)
  le_antisymm p q h k := by
    apply Cohen.ext
    funext v
    by_cases hp : p.val v = none
    · by_cases hq : q.val v = none
      · rw [hp,hq]
      · exact h v hq
    · exact (k v hp).symm

instance : OrderTop (Cohen V A) where
  top := ⟨fun _ => none, by simp⟩
  le_top p v hv := False.elim (hv rfl)

open Classical in
noncomputable def restrict (p : Cohen V A) (r : Set V) : Cohen V A where
  val v := if v ∈ r then p.val v else none
  fin := p.fin.subset fun v hv => by
    by_cases h : v ∈ r <;> simp [h] at hv ⊢
    exact hv

theorem compat {p q : Cohen V A}
    (agree : ∀ v ∈ p.supp ∩ q.supp, p.val v = q.val v) : Compatible p q := by
  classical
  let w : Cohen V A := {
    val v := if v ∈ p.supp then p.val v else q.val v
    fin := (p.fin.union q.fin).subset fun v hv => by
      by_cases h : v ∈ p.supp
      · exact Or.inl h
      · exact Or.inr (by simpa [h] using hv) }
  refine ⟨w, ?_, ?_⟩
  · intro v hv
    simp [w, hv]
  · intro v hv
    by_cases h : v ∈ p.supp
    · simpa [w, h] using agree v ⟨h,hv⟩
    · simp [w,h]

theorem thins [Countable A] (reg : τ.IsRegular) (few : Delta.FewRoots τ V) :
    Thins τ (Cohen V A) := by
  intro I q big
  obtain ⟨r, s, sys, hs⟩ := Delta.large_system reg few (fun i => (q i).supp)
    big fun i => (lt_aleph0_iff_set_finite.mpr (q i).fin).trans_le reg.aleph0_le
  have pos := aleph0_pos.trans_le reg.aleph0_le
  obtain ⟨i⟩ := mk_ne_zero_iff.mp (pos.trans hs).ne'
  let _ := ((q i.val).fin.subset (sys.1 _ i.property)).to_subtype
  obtain ⟨t, sub, ht, eq⟩ := Delta.thin reg.aleph0_le s hs
    (fun j => fun v : r => (q j).val v.val) (mk_le_aleph0.trans reg.aleph0_le)
  obtain ⟨j⟩ := mk_ne_zero_iff.mp (pos.trans ht).ne'
  let base := (q j.val).restrict r
  have same (k) (hk : k ∈ t) (v) (hv : v ∈ r) : (q k).val v = base.val v := by
    simpa [base, restrict, hv] using congrFun
      (eq k hk j.val j.property) (⟨v,hv⟩ : r)
  refine ⟨t,base,ht,?_,?_⟩
  · intro k hk v hv
    have hr : v ∈ r := by
      by_contra no
      exact hv (by simp [base,restrict,no])
    exact same k hk v hr
  · intro u hu inf p hp
    obtain ⟨k, hk, fresh⟩ := Delta.fresh sys (hu.trans sub) inf p.fin
    refine ⟨k,hk,compat ?_⟩
    intro v hv
    have vr := fresh ⟨hv.2,hv.1⟩
    have e := same k (hu hk) v vr
    have supp : v ∈ base.supp := by
      change base.val v ≠ none
      rw [← e]
      exact hv.2
    exact (hp v supp).trans e.symm

end Cohen

theorem level_product {L : Set V → RealCode} {X Y : Type} {A : Type} [Countable A]
    (reg : τ.IsRegular) (roots : ∀ T : Type, Delta.FewRoots τ T) :
    Thins τ ((Q L × Cohen X A) × Cohen Y ℕ) :=
  Thins.prod (Thins.prod (Q.thins reg (roots V)) (Cohen.thins reg (roots X)))
    (Cohen.thins reg (roots Y))

end Continuum
