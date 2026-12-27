import SingularAdaptSource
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

theorem Split.points (s : Split P κ) : ClosurePoints (Order.succ κ) P := by
  obtain ⟨Y,Z,_,_,e,m,c⟩ := s.data
  exact product_points s.inf m c e

theorem basis (h : width 1 ≤ κ) : Basis (Base κ) 0 0 := by
  have cl := baseClosed h
  have low := lowSplit h
  refine ⟨Nat.zero_le _,?_,?_,?_,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  · intro j l
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · apply closure_points (height_reg 0) (Projection.id _)
      · rw [Arrays.first_card]; exact cl
      exact trivial_cc (height_reg 0) _
    exact low.points
  · intro j l
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact Prescription.collect cl
    exact low.collection
  · intro j l I sz
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · exact (initial.data.collapsed 0 (Nat.zero_le _) I sz).map (Hits.transfer
        (compose (Projection.left _ _) (Projection.left _ _)))
    · exact (initial.data.collapsed 1 le_rfl I sz).map (Hits.transfer
        (compose (Projection.left _ _) (Projection.left _ _)))
    exact (adjustHits (infinite 1) sz).map (Hits.transfer (compose (Projection.left _ _) (right _ _)))

theorem advance (b : Basis P 0 0) (cl : ShortClosed ℵ₁ R)
    (cc : π.QuotientCC (height 2)) : Basis R 0 0 := by
  refine ⟨Nat.zero_le _,?_,?_,fun j l I sz =>
    (b.collapsed j l I sz).map (Hits.transfer π),fun _ l => (Nat.not_lt_zero _ l).elim⟩
  · intro j l
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · apply closure_points (height_reg 0) (Projection.id _)
      · rw [Arrays.first_card]; exact cl
      exact trivial_cc (height_reg 0) _
    exact lift_points (b.points 1 le_rfl) cc
  intro j l
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact Prescription.collect cl
  exact (b.pool 1 le_rfl).retain cc le_rfl (b.collect 1 le_rfl)

theorem last (b : Basis P 0 0) (cc : π.QuotientCC ℵ₁) : Basis R 0 0 := by
  rw [← Arrays.first_card] at cc
  have c := b.pool 0 (Nat.zero_le _)
  refine ⟨Nat.zero_le _,?_,?_,fun j l I sz =>
    (b.collapsed j l I sz).map (Hits.transfer π),fun _ l => (Nat.not_lt_zero _ l).elim⟩
  · exact fun j l => lift_points (b.points _ l)
      (c.widen cc (height_reg j) (height_strict.monotone (Nat.succ_le_succ (Nat.zero_le j))))
  exact fun j l => c.retain cc (infinite j) (b.collect _ l)

end Singular.Signal.Adapt
end
