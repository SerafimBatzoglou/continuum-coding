import Continuum.ImageOrdinals

/-! # Positions in the order type of a named initial image -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}

open Set
variable {a : I} {b : J}


open FiniteHeight.Values (Jech615 RealizesRelation FoundedAt ExtensionalAt downSequence)
variable {E : Index κ → I → Value P} {u v w : Index κ}

variable [Nonempty P] [LinearOrder I] {g : Iio u → Obj P} {α β : Ordinal.{0}}


def Located (E : Index κ → I → Value P) {u : Index κ} (g : Iio u → Obj P)
    (p : P) (x : I) (α : Ordinal.{0}) :=
  ∃ i : Iio u, (E i.val x).atCond p ∧ (g i =ᴮ ground P α).atCond p

variable {x y : I} {δ γ : Ordinal.{0}}

omit [LinearOrder I] in
theorem Located.down (h : Located E g p x δ) (l : q ≤ p) : Located E g q x δ := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨i,Value.down _ l a,Value.down _ l b⟩

omit [LinearOrder I] in
theorem Located.mem (h : Located E g p x δ) : (imageBefore E u x).atCond p := by
  obtain ⟨i,a,_⟩ := h
  exact pick_at i a

omit [LinearOrder I] in
theorem locate_at (bij : ∀ p, BijAt p E) (e : (family g =ᴮ ground P α).atCond p)
    (lt : δ < α) : ∃ q ≤ p, ∃ x, Located E g q x δ := by
  have m := mem_subst (eq_refl _ _) (eq_flip e) (mem_lt lt p)
  obtain ⟨q,l,i,a⟩ := (family_mem ..).mp m p le_rfl
  obtain ⟨r,d,x,b⟩ := (some_at ..).mp ((bij q).total i.val) q le_rfl
  exact ⟨r,d.trans l,x,i,b,eq_flip (Value.down _ d a)⟩

omit [LinearOrder I] in
theorem locate_element (e : (family g =ᴮ ground P α).atCond p)
    (m : (imageBefore E u x).atCond p) : ∃ q ≤ p, ∃ δ < α, Located E g q x δ := by
  obtain ⟨q,l,i,a⟩ := (some_at ..).mp m p le_rfl
  have h := mem_subst (eq_refl _ _) (Value.down _ l e) (family_entry g i q)
  obtain ⟨r,d,δ,lt,b⟩ := (mem_ground ..).mp h q le_rfl
  exact ⟨r,d.trans l,δ,lt,i,Value.down _ d a,b⟩

theorem located_lt (bij : ∀ p, BijAt p E) (h : RealizesRelation p (induced E u) g)
    (a : Located E g p x δ) (b : Located E g p y γ) : x < y ↔ δ < γ := by
  obtain ⟨i,m,e⟩ := a
  obtain ⟨j,n,d⟩ := b
  rw [← induced_at bij (i := i) (j := j) m n,h.rel i j p le_rfl]
  exact ⟨fun t => lt_of_mem (mem_subst e d t),
    fun l => mem_subst (eq_flip e) (eq_flip d) (mem_lt l p)⟩

end Continuum.Preparation.Batch
end
