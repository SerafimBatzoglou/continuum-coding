import Continuum.GroundOrdinal
import Flypitch4.Zfc

/-! # Transitive sets of transitive sets and their cuts in the ground ordinals -/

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

def OrdAt (x : Obj P) (p : P) :=
  TransitiveAt x p ∧ ∀ y : Obj P, ∀ q ≤ p, (y ∈ᴮ x).atCond q → TransitiveAt y q

theorem ord_member {x y : Obj P} (h : OrdAt x p) (qp : q ≤ p) (m : (y ∈ᴮ x).atCond q) :
    OrdAt y q :=
  ⟨h.2 y q qp m, fun z r rq g => h.2 z r (rq.trans qp)
    (h.1 y z r (rq.trans qp) ((y ∈ᴮ x).down rq m) g)⟩

theorem ground_ord (a : Ordinal.{0}) (p : P) : OrdAt (ground P a) p := by
  refine ⟨ground_transitive a p,?_⟩
  intro x q _ hx y z r rq hy hz
  apply (z ∈ᴮ x).regular
  intro s sr
  obtain ⟨t,ts,b,_,e⟩ := (mem_ground ..).mp hx s (sr.trans rq)
  have m := mem_subst (eq_refl _ _) e ((y ∈ᴮ x).down (ts.trans sr) hy)
  have h := ground_transitive b t y z t le_rfl m ((z ∈ᴮ y).down (ts.trans sr) hz)
  exact ⟨t,ts,mem_subst (eq_refl _ _) (eq_flip e) h⟩

theorem domain_transitive (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (p : P) :
    TransitiveAt (domain κ P) p := by
  intro x y q _ hx hy
  rw [domain_characterization inf cap] at hx ⊢
  intro r rq
  obtain ⟨s,sr,z,f,hz,tr,cv⟩ := hx r rq
  exact ⟨s,sr,z,f,tr _ _ s le_rfl hz ((y ∈ᴮ x).down (sr.trans rq) hy),tr,cv⟩

theorem eq_iff (x y : Obj P) (p : P) :
    (x =ᴮ y).atCond p ↔ ∀ z : Obj P, ∀ q ≤ p, (z ∈ᴮ x).atCond q ↔ (z ∈ᴮ y).atCond q := by
  rw [eq_iff_subset_subset,subset_unfold',subset_unfold']
  simp only [inf_at,all_at,imp,imp_at]
  exact ⟨fun h z q l => ⟨h.1 z q l,h.2 z q l⟩,
    fun h => ⟨fun z q l => (h z q l).mp,fun z q l => (h z q l).mpr⟩⟩

theorem cut (x : Obj P) (tr : TransitiveAt x p)
    (sub : ∀ y : Obj P, ∀ q ≤ p, (y ∈ᴮ x).atCond q → (y ∈ᴮ ground P a).atCond q) :
    ∃ q ≤ p, ∃ b ≤ a, (x =ᴮ ground P b).atCond q := by
  let S := {b : Ordinal.{0} | ¬ (ground P b ∈ᴮ x).atCond p}
  have ha : a ∈ S := fun h => (lt_irrefl a) (lt_of_mem (sub _ p le_rfl h))
  let b := sInf S
  have miss : ¬ (ground P b ∈ᴮ x).atCond p := csInf_mem ⟨a,ha⟩
  have low (c : Ordinal.{0}) (lt : c < b) : (ground P c ∈ᴮ x).atCond p :=
    by_contra fun h => lt.not_ge (csInf_le' (show c ∈ S from h))
  have fail : ¬ dense p (ground P b ∈ᴮ x).atCond :=
    fun h => miss ((ground P b ∈ᴮ x).regular h)
  unfold dense at fail
  push Not at fail
  obtain ⟨q,qp,hq⟩ := fail
  refine ⟨q,qp,b,csInf_le' ha,(eq_iff ..).mpr ?_⟩
  intro y r rq
  constructor
  · intro hy
    apply (mem_ground ..).mpr
    intro s sr
    obtain ⟨t,ts,c,_,e⟩ := (mem_ground ..).mp (sub _ _ (rq.trans qp) hy) s sr
    have tq := ts.trans (sr.trans rq)
    have hc := mem_subst e (eq_refl _ _) ((y ∈ᴮ x).down (ts.trans sr) hy)
    rcases lt_trichotomy c b with lt|eq|gt
    · exact ⟨t,ts,c,lt,e⟩
    · subst c
      exact (hq t tq hc).elim
    · exact (hq t tq (tr _ _ t (tq.trans qp) hc (mem_lt gt _))).elim
  · intro hy
    apply (y ∈ᴮ x).regular
    intro s sr
    obtain ⟨t,ts,c,lt,e⟩ := (mem_ground ..).mp hy s sr
    exact ⟨t,ts,mem_subst (eq_flip e) (eq_refl _ _)
      ((ground P c ∈ᴮ x).down (ts.trans (sr.trans (rq.trans qp))) (low c lt))⟩

end Internal

end Continuum.SmallName
end
