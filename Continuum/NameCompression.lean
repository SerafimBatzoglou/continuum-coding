module

public import Continuum.NameLaws

/-! # Thinning locally enumerated names to hereditary size κ by the ccc -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

open Set
variable {μ : Cardinal.{0}} [Preorder P]

/-- The slot ℓ permits one value at a time. Every active child occurs
densely, and choices on overlapping conditions must agree there. The
list may be partial and may repeat a value at different slots. -/
def Enumerated (κ : Cardinal.{0}) {I : Type} (a : I → P) (x : I → SmallName μ P)
    (p : P) : Prop :=
  ∃ D : Index κ → I → P → Prop,
    (∀ i, joint p (a i) fun q => ∃ r ≤ q, ∃ l, D l i r) ∧
    ∀ l i j r s, D l i r → D l j s → ∀ u ≤ r, u ≤ s → same (x i) (x j) u

def Local (κ : Cardinal.{0}) : SmallName μ P → P → Prop
  | .node _ _ a x, p => Enumerated κ a x p ∧ ∀ i, joint p (a i) (Local κ (x i))

def widen (le : κ ≤ μ) : SmallName κ P → SmallName μ P
  | .node I h a x => .node I (h.trans le) a (fun i => (x i).widen le)

theorem widen_local (le : κ ≤ μ) (x : SmallName κ P) (p : P) :
    Local κ (widen le x) p := by
  induction x generalizing p with
  | node I h a x ih =>
    rw [widen,Local]
    obtain ⟨f⟩ : Nonempty (I ↪ Index κ) := (le_def _ _).mp (h.trans_eq (mk_ord_toType _).symm)
    refine ⟨⟨fun l i _ => f i = l,fun i q _ _ => ⟨q,le_rfl,_,rfl⟩,?_⟩,
      fun i q _ _ => ih i q⟩
    intro l i j r s hi hj u _ _
    rw [f.injective (hi.trans hj.symm)]
    exact same.refl _ _

theorem compress (inf : ℵ₀ ≤ κ) (le : κ ≤ μ) (ccc : CCC P)
    (x : SmallName μ P) (p : P) (small : Local κ x p) :
    ∃ y : SmallName κ P, same x (widen le y) p := by
  induction x generalizing p with
  | node I h a x ih =>
    rw [Local] at small
    obtain ⟨⟨D,full,coh⟩,child⟩ := small
    let S (l : Index κ) := {r : P | r ≤ p ∧ ∃ i, r ≤ a i ∧ D l i r}
    choose t sub anti maximal using fun l => antichain (S l)
    let B := Σ l, ↥(t l)
    have bound : #B ≤ κ := by
      rw [mk_sigma]
      apply (sum_le_mk_mul_iSup _).trans
      rw [mk_ord_toType]
      apply (mul_le_mul' (le_refl _) _).trans_eq (mul_eq_self inf)
      exact ciSup_le' fun l => (mk_le_aleph0_iff.mpr (ccc _ (anti l)).to_subtype).trans inf
    let b : B → P := fun j => j.2.val
    have ok (j : B) : b j ∈ S j.1 := sub _ j.2.property
    choose i active slot using fun j : B => (ok j).2
    choose y ey using fun j : B => ih (i j) (b j) (child _ _ (ok j).1 (active j))
    refine ⟨.node B bound b y,?_⟩
    rw [widen,same]
    constructor
    · intro k q qp qa r rq
      obtain ⟨s,sr,l,chosen⟩ := full k r (rq.trans qp) (rq.trans qa)
      have hs : s ∈ S l := ⟨sr.trans (rq.trans qp),k,sr.trans (rq.trans qa),chosen⟩
      obtain ⟨v,hv,u,us,uv⟩ := maximal l s hs
      let j : B := ⟨l,v,hv⟩
      exact ⟨u,us.trans sr,j,uv,(coh l k (i j) s v chosen (slot j) u us uv).trans
        ((ey j).mono uv)⟩
    · intro j q _ qb r rq
      exact ⟨r,le_rfl,i j,(rq.trans qb).trans (active j),(ey j).mono (rq.trans qb)⟩

end Continuum.SmallName
