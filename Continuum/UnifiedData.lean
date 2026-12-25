module

public import Continuum.Unified

/-! # Sufficient final-model data for satisfaction of the concrete sentence -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Unified
open Cardinal Language Template Tower Tower.Syntax

variable {m i : ℕ}

variable {k : ℕ}

/-- These are hypotheses on a single universe. Producing them by forcing
is a distinct part of the manuscript. -/
structure Data (k : ℕ) where
  key : Set (Points 1)
  truth : ∀ j, Test.E (mu j) ↔ ∃ l, tag (l,digit key l) = j
  table : Tab (k+1)
  supply : Supply key k table
  forest : Family (k+1)
  tree : Correct table forest
  output : Index (k+1) → Set (Points (k+1))
  label : Index (k+1) → Bool
  bottom : ∀ b, BottomRule forest b (output b) (label b)
  onto : Function.Surjective output
  stationary : ∀ b, label b = true ↔ IsStationary (output b)
  reals : base (k+2) ≤ 2 ^ ℵ₀

namespace Data
variable (D : Data k) (h : 2 ≤ k+1)

theorem exact_graph (b : Index (k+1)) (x d : V (k+1)) :
    G (matrix h) (atIndex b).val x d ↔
      x = (asSet (D.output b)).val ∧ d = bit (k+1) (D.label b) := by
  rw [graph_iff]
  have rule := decoding (E := E) D.truth D.supply D.tree (D.bottom b)
  constructor
  · rintro ⟨hx,s,rfl,r⟩
    obtain ⟨eq,rfl⟩ := (rule _ _).mp r
    let z : Subsets (top (k+1)) := ⟨x,hx⟩
    have g : power (k+1) z = D.output b := eq
    exact ⟨congrArg Subtype.val ((power (k+1)).injective
      (g.trans ((power (k+1)).apply_symm_apply _).symm)),rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨(asSet _).property,_,rfl,(rule _ _).mpr ⟨view_asSet _,rfl⟩⟩

def enumeration : Enumeration (matrix h) where
  values := D.output
  tags i := bit (k+1) (D.label i)
  onto := D.onto
  graph := D.exact_graph h
  bit i := (unit_iff _).symm.trans ((bit_iff _).trans (D.stationary i))
  zero i := by
    rw [← D.stationary,← empty_iff,← bit_iff]
    exact ⟨fun z o => o.1 z,fun no =>
      ((bit_cases _).mpr ⟨_,rfl⟩).resolve_right no⟩

include D in
theorem satisfies (hn : 3 ≤ k+2) :
    (sigma (k+2) hn).holds (Rel (Height.At (base (k+2)))) :=
  (over_H hn (matrix (n := k) (by omega))).mpr
    ⟨D.reals,⟨D.enumeration (by omega)⟩⟩

end Data
end Continuum.FiniteHeight.Unified
end
