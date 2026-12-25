import Continuum.GroveChain

/-! # The relative chain condition and power bound on adjusted coordinates -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

open scoped Classical


namespace Stage
open TableOrder.Sheet (Catalog slot few code)
open Iteration.ListName (prod)
variable {a c : Stage P θ ρ I} {τ ν : Cardinal.{0}} {C : Catalog P ρ τ}
    {inf : ℵ₀ ≤ τ} {le : θ ≤ τ} {succ : ρ = Order.succ τ}

variable {n m : ℕ}
local notation "trees" => Stage P (Batch.height m) (Batch.height (m+1)) I

theorem quotient (it : Iterated n P) (l : m < n) :
    (prior P (Batch.height m) (Batch.height (m+1)) I).QuotientCC (Batch.height (m+2)) := by
  have sz : #(Index (width m)) < Batch.height (m+1) :=
    (mk_ord_toType _).trans_lt (Order.lt_succ _)
  obtain ⟨C,all⟩ := it.data.matrices l sz sz
  have pow : width (m+1) ^ width m = width (m+1) := by
    rw [width,← power_mul,mul_eq_self (infinite _)]
  exact ThinDense.quotient it (j := m+1)
    (thin (C := C) all (infinite m) (height_le m) rfl (height_le (m+1)) pow.le)

theorem upper_density (it : Iterated (m+2) P) (size : #I ≤ width (m+2)) :
    DenseSize (width (m+2)) trees := by
  have sz : #(Index (width m)) < Batch.height (m+1) :=
    (mk_ord_toType _).trans_lt (Order.lt_succ _)
  obtain ⟨C,all⟩ := it.data.matrices (show m < m+2 by omega) sz sz
  have pow : width (m+2) ^ width m = width (m+2) := by
    rw [width,← power_mul,mul_eq_left (infinite (m+1)) (increasing.monotone (by omega))
      (aleph0_pos.trans_le (infinite m)).ne']
  exact density (C := C) all (infinite m) (height_le m) rfl
    ((height_le (m+1)).trans (increasing.monotone (by omega))) size pow
    (DenseSize.of_size it.data.small)

theorem upper_points (it : Iterated n P) (lt : m < n) :
    ClosurePoints (Batch.height (m+2)) trees :=
  lift_points (it.points (m+1)) (quotient it lt)

theorem upper_power (it : Iterated (m+2) P) (size : #I ≤ width (m+2)) :
    Enumerates trees (Batch.height (m+1)) (Batch.height (m+2)) :=
  it.keep_power (Nat.lt_succ_self _) (upper_density it size) (quotient it (by omega))

end Stage
end Continuum.Preparation.Batch.Grove
end
