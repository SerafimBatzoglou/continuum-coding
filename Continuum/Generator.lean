import Continuum.ExecutableGraph

/-! # Executable production of the unified parameter-free sentence for all n ≥ 3 -/

namespace Continuum.FiniteHeight.Tower.Executable
open Language Syntax

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {α : Type} {m i n : ℕ} {Γ : Type 1} {C : Context m Γ}

open Template

/-- This is a total Lean program returning the actual two finite blocks and bounded
syntax tree. No set or semantic argument is required. -/
def generate (n : ℕ) (h : 3 ≤ n) : PiTwo (U (n-2+1)) Reply :=
  sentence (graphMatrix (n-2) (by omega))

theorem generate_eq (n : ℕ) (h : 3 ≤ n) : generate n h = Unified.sigma n h := by
  unfold generate Unified.sigma
  rw [graphMatrix_eq]

theorem plateau (n : ℕ) (h : 3 ≤ n)
    (s : (generate n h).holds (Rel (Height.At (base n)))) (j : ℕ) (hj : j < n) :
    (2 ^ Cardinal.aleph (j : Ordinal.{0}) : Cardinal.{0}) = Cardinal.aleph (n : Ordinal.{0}) := by
  rw [generate_eq] at s
  exact Unified.plateau n h s j hj

end Continuum.FiniteHeight.Tower.Executable
