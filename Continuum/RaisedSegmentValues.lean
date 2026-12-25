import Continuum.RaisedPackPrefix

/-! # All proper initial segments in V and in the hereditary universe -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Preparation.Batch (width infinite height_le)
open Template Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : NodeAt (m+1) → Obj P → Value P}
    {x y z : Obj P} {i j : NodeAt (m+1)}

open Language.Matrix (add)
open Iteration.Final
variable {F : Language.Matrix (Params m)}

variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}

def segment (D : Obj P → Value P) (G : NodeAt (m+1) → Obj P → Value P) (A : Obj P) :=
  ⨆ y : Obj P, D y ⊓ ⨅ x : Obj P,
    (x ∈ᴮ A ⟹ earlier G x y) ⊓ (earlier G x y ⟹ x ∈ᴮ A)

theorem segment_at :
    (segment D G A).atCond p ↔ dense p fun q =>
      ∃ y, (D y).atCond q ∧ ∀ x, Same q (x ∈ᴮ A) (earlier G x y) := by
  simp only [segment,some_at,inf_at,all_at,imp,imp_at,dense,Same]
  constructor
  · intro h q l
    obtain ⟨r,d,y,b,m⟩ := h q l
    exact ⟨r,d,y,b,fun x t k => ⟨(m x).1 t k,(m x).2 t k⟩⟩
  · intro h q l
    obtain ⟨r,d,y,b,m⟩ := h q l
    exact ⟨r,d,y,b,fun x => ⟨fun t k => (m x t k).mp,fun t k => (m x t k).mpr⟩⟩

variable (a : ListAt p D G)
include a

theorem ListAt.proper_ranges (cap : CollectsAt (width m) P) (l : q ≤ p) :
    (segment D G A).atCond q ↔ dense q fun r => ∃ i, RangeAt G A i r := by
  rw [segment_at]
  constructor
  · intro h r d
    obtain ⟨s,k,y,b,f⟩ := h r d
    have sp := k.trans (d.trans l)
    obtain ⟨t,o,i,g⟩ := (some_at ..).mp (a.first_total sp b) s le_rfl
    exact ⟨t,o.trans k,i,fun x v u => (f x v (u.trans o)).trans
      (a.endpoint ((u.trans o).trans sp) (Value.down _ u g)).symm⟩
  · intro h r d
    obtain ⟨s,k,i,b⟩ := h r d
    have sp := k.trans (d.trans l)
    obtain ⟨t,o,y,g,j⟩ := (some_at ..).mp (a.proper cap i) s sp
    exact ⟨t,o.trans k,y,g,fun x v u => (b x v (u.trans o)).trans
      (a.cut ((u.trans o).trans sp) (Value.down _ u g) (Value.down _ u j))⟩

theorem ListAt.segments (c : Certified p G φ) (lev : Batch.AdjustedLevels P m)
    (cap : CollectsAt (width m) P) {H : Obj P → Value P}
    (inc : ∀ x, Packed (width m) x → H x = ⊤) (A : Obj P) :
    Same p (query m A (Prefix.formula φ) H) (segment D G A) := by
  intro q l
  rw [a.proper_ranges cap l]
  constructor
  · intro h r d
    obtain ⟨s,k,_,_,g⟩ := (some_at ..).mp h r d
    obtain ⟨t,o,i,b⟩ := a.prefix_sound c lev (k.trans (d.trans l)) g s le_rfl
    exact ⟨t,o.trans k,i,b⟩
  · intro h
    apply Value.regular
    intro r d
    obtain ⟨s,k,i,b⟩ := h r d
    obtain ⟨t,o,B,w,e,u⟩ := a.prefix_complete c lev cap i s (k.trans (d.trans l))
    have eq := e.eq (b.down o)
    refine ⟨t,o.trans k,query_subst eq (pick_at w.val ⟨?_,u⟩)⟩
    rw [inc w.val w.property]
    trivial

end Continuum.FiniteHeight.Raised
end
