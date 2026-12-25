import Continuum.ThinComposition

/-! # The top tree forcing followed by its table over the preliminary iteration -/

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

open Fol TableOrder Grove
open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
variable {m : ℕ}
local notation "θ" => height m
local notation "ρ₀" => height (m+1)
local notation "μ₀" => height (m+2)
local notation "Trees" => Grove.Stage P θ ρ₀ I
local notation "π₀" => Grove.Stage.prior P θ ρ₀ I
variable {F : Books (height (m+1)) (height (m+2)) (Grove.Stage P (height m) (height (m+1)) I)}
    {D : Address (height (m+1)) (height (m+2)) → Value (Grove.Stage P (height m) (height (m+1)) I)}

theorem Iterated.tree_thin (it : Iterated (m+2) P) :
    ThinDense π₀ μ₀ := by
  have sz : #(Index (width m)) < ρ₀ := (mk_ord_toType _).trans_lt (Order.lt_succ _)
  obtain ⟨C,all⟩ := it.data.matrices (show m < m+2 by omega) sz sz
  have pow : width (m+1) ^ width m = width (m+1) := by
    rw [width,← power_mul,mul_eq_self (infinite _)]
  exact Grove.Stage.thin (C := C) all (infinite m) (height_le m) rfl (height_le (m+1)) pow.le

theorem Iterated.tree_matrices (it : Iterated (m+2) P) :
    ListsBits Trees (Index (width m)) (Index (width m)) ρ₀ := by
  have sz : #(Index (width m)) < ρ₀ := (mk_ord_toType _).trans_lt (Order.lt_succ _)
  exact (Grove.Stage.adjusted_fusion it (show m ≤ m+2 by omega)).matrices sz sz
    (it.data.matrices (show m < m+2 by omega) sz sz)

theorem Iterated.tree_settings (it : Iterated (m+2) P) (bij : ∀ b p, BijAt p (F b)) :
    Sheet.Settings F (width m) :=
  ⟨infinite m,rfl,Grove.Stage.points it m (Nat.le_succ _),
    (Grove.Stage.adjusted_fusion it (show m ≤ m+2 by omega)).collect le_rfl (it.collect m),bij⟩

variable [Nonempty (Grove.Stage P (height m) (height (m+1)) I)]

theorem Iterated.tree_table_thin (it : Iterated (m+2) P) (bij : ∀ b p, BijAt p (F b)) :
    ThinDense (compose (Sheet.prior F D) π₀) μ₀ := by
  obtain ⟨C,all⟩ := it.tree_matrices (I := I)
  have pow : width (m+1) ^ width m = width (m+1) := by
    rw [width,← power_mul,mul_eq_self (infinite _)]
  exact it.tree_thin.comp
    (Sheet.thin_dense (B := C) all (infinite m) rfl (height_le (m+1)) pow.le
      (height_reg m) (it.tree_settings bij).cp bij) sheet_restricts

theorem Iterated.tree_table_cc (it : Iterated (m+2) P) (bij : ∀ b p, BijAt p (F b)) :
    (compose (Sheet.prior F D) π₀).QuotientCC μ₀ :=
  ThinDense.quotient it (j := m+1) (it.tree_table_thin bij)

theorem Iterated.tree_table_density (it : Iterated (m+2) P) (sz : #I ≤ width (m+2)) :
    DenseSize (width (m+2)) (Sheet F D) := by
  obtain ⟨C,all⟩ := it.tree_matrices (I := I)
  have pow : width (m+2) ^ width m = width (m+2) := by
    rw [width,← power_mul,mul_eq_left (infinite (m+1)) (increasing.monotone (by omega))
      (aleph0_pos.trans_le (infinite m)).ne']
  exact Sheet.density (B := C) all (infinite m) rfl
    ((height_le (m+1)).trans (increasing.monotone (by omega))) (height_le (m+2)) pow
    (Grove.Stage.upper_density it sz)

end Continuum.Preparation.Batch
end
