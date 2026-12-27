import SingularAdaptBounds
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

open Prescription (Layer back)
variable {L : Signal.Data I (Source κ J)}

theorem boardCC (h : width 1 ≤ κ) :
    (compose (Board.head L) (under κ J)).QuotientCC (height 2) :=
  (lowSplit h).quotient (sourceThin.comp (boardThin le_rfl (expLe (infinite 0)).le)
    boardRestricts)

theorem boardClosed [Nonempty I] (h : width 1 ≤ κ) : ShortClosed ℵ₁ (Board L) :=
  (Board.over L).closed (sourceClosed h)

theorem boardBounds [Nonempty I] (h : width 2 ≤ κ) : Bounds κ (Board L) :=
  (Bounds.base h).pass (boardClosed (priorWidth.trans h)) (boardCC (priorWidth.trans h))

theorem layerBounds (a : Bounds κ P) (cl : ShortClosed ℵ₁ P) : Bounds κ (Layer P) := by
  obtain ⟨T⟩ := Arrays.traces (P := P) (V := Arrays.Data)
  exact a.pass ((Prescription.over P).closed cl) (T.quotient (a.low.pool 1 le_rfl))

end Singular.Signal.Adapt
end
