import SingularAdaptBasis
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open StationaryName

structure Bounds (κ : Cardinal.{0}) (P : Type) [Preorder P] : Prop where
  enough : width 2 ≤ κ
  low : Basis P 0 0
  points : ∀ μ, width 2 ≤ μ → μ ≤ κ → ClosurePoints (Order.succ μ) P
  collect : ∀ μ, width 2 ≤ μ → μ ≤ κ → CollectsAt μ P
  list : ∀ I : Type, #I ≤ 2 ^ κ → Nonempty (Hits P (Order.succ κ) I)

theorem priorWidth : width 1 ≤ width 2 := (increasing (Nat.lt_succ_self 1)).le

theorem Bounds.base (h : width 2 ≤ κ) : Bounds κ (Base κ) :=
  ⟨h,basis (priorWidth.trans h),fun _ m l => (highSplit m l).points,
    fun _ m l => (highSplit m l).collection,
    fun _ sz => (adjustHits ((infinite 2).trans h) sz).map (Hits.transfer (right _ _))⟩

theorem Bounds.pass (a : Bounds κ P) (cl : ShortClosed ℵ₁ R)
    (cc : π.QuotientCC (height 2)) : Bounds κ R := by
  have pool := a.low.pool 1 le_rfl
  refine ⟨a.enough,advance a.low cl cc,?_,?_,fun _ sz => (a.list _ sz).map (Hits.transfer π)⟩
  · intro μ h l
    have lo := (infinite 2).trans h
    exact lift_points (a.points _ h l) (pool.widen cc
      ⟨isRegular_succ lo,lo.trans_lt (Order.lt_succ _)⟩ (Order.succ_le_succ (priorWidth.trans h)))
  exact fun _ h l => pool.retain cc (priorWidth.trans h) (a.collect _ h l)

theorem Bounds.endStep (a : Bounds κ P) (cc : π.QuotientCC ℵ₁) : Bounds κ R := by
  refine ⟨a.enough,last a.low cc,?_,?_,fun _ sz => (a.list _ sz).map (Hits.transfer π)⟩
  · rw [← Arrays.first_card] at cc
    intro μ h l
    have lo := (infinite 2).trans h
    exact lift_points (a.points _ h l) ((a.low.pool 0 (Nat.zero_le _)).widen cc
      ⟨isRegular_succ lo,lo.trans_lt (Order.lt_succ _)⟩ (Order.succ_le_succ lo))
  rw [← Arrays.first_card] at cc
  exact fun _ h l => (a.low.pool 0 (Nat.zero_le _)).retain cc
    ((infinite 2).trans h) (a.collect _ h l)

end Singular.Signal.Adapt
end
