import SingularAdaptBuilt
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

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt Combined FinitePart extension_refl)
open Iteration.ListName (prod cohen)
open Iteration.Blocks (Coord Entries full slot)
open StationaryName (Name)
open Prescription (Layer setup back)

variable {L : Signal.Data I (Source κ (Slots κ))}

open SmallName Language
open Iteration.Final (Same)
open Singular.Wide.Param (Plateau)
open Stage (TrueHeight)

theorem construct [Nonempty I] (h : width 2 ≤ κ) (i : #I ≤ 2 ^ κ)
    (L : Signal.Data I (Origin κ)) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Nonempty (Built κ L R) := by
  obtain ⟨T,t,D,Y,v⟩ := obtainPlan h i L
  have j := priorWidth.trans h
  have : Nonempty (Origin κ) :=
    nonempty_of_closed aleph0_lt_aleph_one.le (sourceClosed j)
  have : Nonempty (Layer (Board L)) := nonempty_of_closed aleph0_lt_aleph_one.le
    ((Prescription.over _).closed (boardClosed j))
  have : Nonempty D.Cond := ⟨D.start (⟨Classical.arbitrary (Layer (Board L)),⊤⟩,⊤)⟩
  exact ⟨D.Cond,inferInstance,‹Nonempty D.Cond›,built h t v⟩


end Singular.Signal.Adapt
end
