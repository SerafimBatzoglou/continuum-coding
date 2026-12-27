import OmegaAD.Terms

noncomputable section
namespace OmegaAD.Logic
open Continuum Language Value Pattern
variable {Γ : Type} {C : Context Γ} {g : Guard} {s t u v : Γ → I}

namespace Term

def zero (g : Guard) (C : Context Γ) : Term g C (fun _ => nat 0) where
  graph := by
    intro Δ B π h t y
    let f := Fact.each (g := g) (F := fun a i => ¬i < t a)
      (Fact.not ((Ref.last B).lt y.up))
    apply Fact.change f
    intro a
    exact ⟨fun z => le_antisymm (le_of_not_gt (z _)) (Pattern.zero_le _),
      fun e i => by rw [e]; exact (Pattern.zero_le i).not_gt⟩

def succ (x : Term g C s) : Term g C (fun a => inc (s a)) where
  graph := by
    intro Δ B π h t y
    let z := x.shift h
    let b := Term.last g B
    let f := Fact.each (F := fun a i => i < t a ↔ ¬s (π a) < i)
      (Fact.iffT (b.lt y.term.up) (Fact.not (z.up.lt b)))
    apply Fact.change f
    intro a
    constructor
    · intro e
      exact le_antisymm (le_of_not_gt fun w => (e _).mp w (inc_higher _))
        (inc_le.mpr ((e _).mpr (lt_irrefl _)))
    · intro e i
      rw [e,below_inc,not_lt]

def numeral (g : Guard) (C : Context Γ) : (n : ℕ) → Term g C (fun _ => nat n)
  | 0 => zero g C
  | n+1 => by rw [nat_succ]; exact (numeral g C n).succ

def plus (x : Term g C s) : (n : ℕ) → Term g C (fun a => OmegaAD.jump (s a) n)
  | 0 => x
  | n+1 => (plus x n).succ

def le (x : Term g C s) (y : Term g C t) : Fact g C (fun a => s a ≤ t a) :=
  Fact.change (Fact.not (y.lt x)) fun _ => not_lt

def maxT (x : Term g C s) (y : Term g C t) : Term g C (fun a => max (s a) (t a)) where
  graph := by
    intro Δ B π h u z
    let X := x.shift h
    let Y := y.shift h
    let Z := z.term (g := g)
    let f := Fact.either (Fact.both (X.le Y) (Z.eqT Y)) (Fact.both (Y.le X) (Z.eqT X))
    apply Fact.change f
    intro a
    constructor
    · rintro (⟨l,e⟩ | ⟨l,e⟩)
      · exact e.trans (max_eq_right l).symm
      · exact e.trans (max_eq_left l).symm
    · intro e
      rcases le_total (s (π a)) (t (π a)) with h|h
      · exact Or.inl ⟨h,e.trans (max_eq_right h)⟩
      · exact Or.inr ⟨h,e.trans (max_eq_left h)⟩

def earlierT (x : Term g C s) (y : Term g C t) (z : Term g C u) (a : Term g C v) :
    Fact g C (fun b => earlier (s b) (t b) (u b) (v b)) :=
  let A := x.maxT y
  let B := z.maxT a
  Fact.either (A.lt B) (Fact.both (A.eqT B)
    (Fact.either (x.lt z) (Fact.both (x.eqT z) (y.lt a))))

def start (x : Term g C s) : Fact g C (fun a => Start (s a)) :=
  Fact.not (Fact.some (F := fun a i => inc i = s a) ((last g C).succ.eqT x.up))

def limit (x : Term g C s) : Fact g C (fun a => s a ∈ limits) :=
  Fact.both ((numeral g C 0).lt x)
    (Fact.each (F := fun a i => i < s a → inc i < s a)
      (Fact.implies ((last g C).lt x.up) ((last g C).succ.lt x.up)))
end Term
end OmegaAD.Logic
