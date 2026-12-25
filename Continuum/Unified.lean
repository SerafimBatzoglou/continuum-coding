module

public import Continuum.TowerMatrix

/-! # A specific pure-membership sentence and the semantic plateau for every n ≥ 3 -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Unified
open Cardinal Language Template Tower.Syntax

variable {m i : ℕ}

/-- At height n, the top table is at n-1 and there are n-2
strict steps from the first tree to the top. -/
def sigma (n : ℕ) (h : 3 ≤ n) : PiTwo (U (n-2+1)) Reply :=
  sentence (matrix (n := n-2) (by omega))

theorem plateau (n : ℕ) (h : 3 ≤ n)
    (s : (sigma n h).holds (Rel (Height.At (base n)))) (i : ℕ) (hi : i < n) :
    (2 ^ ℵ_ (i : Ordinal.{0}) : Cardinal.{0}) = ℵ_ (n : Ordinal.{0}) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  exact all_powers h (matrix (n := k+1) (by omega)) s i hi

theorem continuum (n : ℕ) (h : 3 ≤ n)
    (s : (sigma n h).holds (Rel (Height.At (base n)))) :
    (2 ^ ℵ₀ : Cardinal.{0}) = ℵ_ (n : Ordinal.{0}) := by
  simpa only [Nat.cast_zero,aleph_zero] using plateau n h s 0 (by omega)

theorem three (s : (sigma 3 le_rfl).holds (Rel (Height.At (ℵ_ 3)))) :
    (2 ^ ℵ₀ : Cardinal.{0}) = ℵ_ 3 :=
  continuum 3 le_rfl s

end Continuum.FiniteHeight.Unified
end
