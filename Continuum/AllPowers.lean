module

public import Continuum.Enumeration

/-! # A fixed finite n and satisfaction at the literal H(ω_n) -/

@[expose] public section
namespace Continuum.FiniteHeight.Template
open Language Cardinal

variable {n : ℕ} (hn : 3 ≤ n) (F : Matrix (Params (n-1)))

theorem interpretation (m : ℕ) (p : Matrix (Params m)) :
    (sentence p).holds (Rel (Height.At (base (m+1)))) ↔
      (sentence p).holds (mem (m := m)) := by
  rw [← height]
  rfl

include hn in
theorem over_H :
    (sentence F).holds (Rel (Height.At (base n))) ↔
      base n ≤ 2 ^ ℵ₀ ∧ Nonempty (Enumeration F) := by
  have e : (n-1)+1 = n := by omega
  have h := (interpretation _ F).trans (enumeration_iff F)
  rwa [congrArg base e] at h

include hn in
theorem all_powers (h : (sentence F).holds (Rel (Height.At (ℵ_ (n : Ordinal.{0})))))
    (i : ℕ) (hi : i < n) :
    (2 ^ ℵ_ (i : Ordinal.{0}) : Cardinal.{0}) = ℵ_ (n : Ordinal.{0}) := by
  have e : (n-1)+1 = n := by omega
  have eq := interpretation _ F
  rw [congrArg base e] at eq
  have val := full_plateau F (eq.mp h) i (by omega)
  rwa [congrArg base e] at val

end Continuum.FiniteHeight.Template
