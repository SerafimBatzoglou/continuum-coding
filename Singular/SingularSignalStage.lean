import SingularSignalResult
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

namespace Stage
open Preparation Sealing BooleanTest
open FiniteHeight (base Points)
open FiniteHeight.Tower.Syntax (first_eq)
open Iteration.Prescribe (compose)
open Iteration.Blocks (Coord block digit slot)

variable {κ τ : Cardinal.{0}} {J : Type}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

theorem arith (h : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : Arithmetic (base 0) (base 1) :=
  Preparation.arithmetic 0 (by
    intro i l
    have : i = 0 := by omega
    subst i
    rw [FiniteHeight.base0,first_eq]
    exact h)

abbrev Origin (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (J : Type) := Sealing.J (arith ch) J
abbrev Forest (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (J : Type) :=
  Sealing.J.tree (I := J) (arith ch)

theorem regular : ShortClosed ℵ₁ (Origin ch J) := by
  rw [← first_eq]
  exact Sealing.J.closed

theorem many : PairKnaster (Order.succ ℵ₁) (Origin ch J) := by
  rw [← first_eq]
  exact Sealing.J.knaster

theorem small (l : ℵ₁ ≤ τ) (cap : τ ^ ℵ₀ ≤ τ) (j : #J ≤ τ) : #(Origin ch J) ≤ τ := by
  rw [← first_eq] at l
  rw [← FiniteHeight.base0] at cap
  exact (Sealing.J.size l j).trans cap

variable {L : Data I (Origin ch J)}

theorem atBoard [Nonempty I] (L : Data I (Origin ch J)) :
    TreesAt (arith ch) (pullTrees (Board.head L) (Forest ch J)) := by
  apply (trees_forced _ _).lift_closed Sealing.J.closed
  exact (congrArg (Board.head L).ClosedOver first_eq).mpr (Board.over L)

theorem aboveBoard [Nonempty I] (L : Data I (Origin ch J))
    {σ : Projection R (Board L)} (o : σ.ClosedOver ℵ₁) :
    TreesAt (arith ch) (pullTrees (compose σ (Board.head L)) (Forest ch J)) := by
  have h : (compose σ (Board.head L)).ClosedOver ℵ₁ :=
    Projection.ClosedOver.comp (Board.over L) o (fun _ => rfl)
  apply (trees_forced _ _).lift_closed Sealing.J.closed
  exact (congrArg (compose σ (Board.head L)).ClosedOver first_eq).mpr h

end Stage
end Singular.Signal
end
