import Continuum.FiniteSequences

/-! # Exponent arithmetic for the actual updated alephs -/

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


variable [Nonempty P]

/-- Include even the empty domain in the inequality. -/
theorem StageData.short_bound (s : StageData P n) (l : i ≤ n) (α : Ordinal.{0})
    (lt : α < (height i).ord) :
    SmallName.Internal.compare (bSet.functions (ground P α) (ground P (height i).ord))
      (ground P (height i).ord) = ⊤ := by
  have h := s.short_maps l (show #α.ToType < height i from
    (mk_toType _).trans_lt (lt_ord.mp lt))
  have u := h.upper (Coordinates.ord P α) (Coordinates.ord P (height i).ord)
  rw [ground_eq P α,ground_eq P (height i).ord]
  rw [ground_eq P (height i).ord] at u
  exact u

theorem constant_bound (α : Ordinal.{0}) (nz : α ≠ 0) :
    SmallName.Internal.compare (ground P μ.ord)
      (bSet.functions (ground P α) (ground P μ.ord)) = ⊤ := by
  have := Ordinal.nonempty_toType_iff.mpr nz
  rw [ground_eq P α,ground_eq P μ.ord]
  exact maps_lower (Coordinates.ord P α) (Coordinates.ord P μ.ord)

theorem StageData.exponent (s : StageData P n) (l : i ≤ n) (α : Ordinal.{0})
    (nz : α ≠ 0) (lt : α < (height i).ord) :
    let a := ground P (height i).ord
    let f := bSet.functions (ground P α) a
    SmallName.Internal.compare f a ⊓ SmallName.Internal.compare a f = ⊤ :=
  inf_eq_top_iff.mpr ⟨s.short_bound l α lt,constant_bound α nz⟩

theorem StageData.predecessor (s : StageData P n) (l : i < n) :
    let a := ground P (height (i+1)).ord
    let f := bSet.functions (ground P (height i).ord) a
    SmallName.Internal.compare f a ⊓ SmallName.Internal.compare a f = ⊤ := by
  have inf : ℵ₀ ≤ height i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact (height_reg i).unct.le
  have nz : (height i).ord ≠ 0 := by
    have h := ord_strictMono (aleph0_pos.trans_le inf)
    rw [ord_zero] at h
    exact h.ne'
  exact s.exponent l _ nz (ord_strictMono ((height_le _).trans_lt (Order.lt_succ _)))

end Continuum.Preparation.Batch
end
