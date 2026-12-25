module

public import Continuum.NameProjection
public import Continuum.Recipes
public import Continuum.Projection

/-! # Support of a tuple of hereditary names on a finite Cohen product -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

open Set
variable {I J A : Type}

noncomputable def cohen (e : I ↪ J) : Extension (Cohen I A) (Cohen J A) where
  send := Cohen.push e
  proj := Cohen.pull e
  mono := Cohen.pull_mono _
  lift := Cohen.exact_lift _
  le p q := by
    constructor
    · intro h
      simpa only [Cohen.pull_push] using Cohen.pull_mono e h
    · intro h
      exact (Cohen.le_push_pull e p).trans (Cohen.push_mono e h)

def supp : SmallName κ (Cohen I A) → Set I
  | .node _ _ a x => ⋃ i, ((a i).supp ∪ supp (x i))

theorem support_bound (inf : ℵ₀ ≤ κ) (x : SmallName κ (Cohen I A)) :
    #x.supp ≤ κ := by
  induction x with
  | node D h a x ih =>
    rw [supp]
    apply (mk_iUnion_le _).trans
    apply (mul_le_mul' h _).trans_eq (mul_eq_self inf)
    apply ciSup_le'
    intro i
    have small := (lt_aleph0_iff_set_finite.mpr (a i).fin).le.trans inf
    exact (mk_union_le _ _).trans ((add_le_add small (ih i)).trans_eq (add_eq_self inf))

theorem recover (e : I ↪ J) (x : SmallName κ (Cohen J A))
    (h : x.supp ⊆ range e) : map (Cohen.push e) (map (Cohen.pull e) x) = x := by
  induction x with
  | node D s a x ih =>
    rw [supp] at h
    have sub i := (iUnion_subset_iff.mp h i)
    rw [map,map]
    congr 1
    · exact funext fun i => Cohen.push_pull e _ ((union_subset_iff.mp (sub i)).1)
    · exact funext fun i => ih i ((union_subset_iff.mp (sub i)).2)

theorem tuple_bound (inf : ℵ₀ ≤ κ) {α : Type} [Fintype α]
    (x : α → SmallName κ (Cohen I A)) : #(⋃ i, (x i).supp) ≤ κ :=
  (mk_iUnion_le _).trans ((mul_le_mul' (mk_lt_aleph0.le.trans inf)
    (ciSup_le' fun i => support_bound inf (x i))).trans_eq (mul_eq_self inf))

end Continuum.SmallName
