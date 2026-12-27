import SingularAdaptPlan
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

def relation (κ : Cardinal.{0}) (j : Slots κ) :=
  Grove.bits (labels 0) (Grove.moveTree (trees κ (Slots κ)) (forest _ j))

def along (L : Signal.Data I (Origin κ)) (π : Projection R (Board L)) (j : Slots κ) :=
  fun n u v => pull (compose π (Board.head L)) (relation κ j n u v)

structure Built (κ : Cardinal.{0}) (L : Signal.Data I (Origin κ)) (R : Type)
    [Preorder R] [Nonempty R] where
  bounds : Bounds κ R
  prior : Projection R (Board L)
  exact : Signal.Exact prior
  tests : ∀ u b,
    cert κ (Adjusted.Compiled.args R (Prescription.label u b)) TestFormula.uniform =
      lit (pull prior (Signal.key L u)) b
  reals : Projection R (Cohen.AddReals (Ix (Order.succ κ)))
  outputs : Ix (Order.succ κ) → Name κ R
  onto : ∀ x : Name κ R, ∀ p, ∃ q ≤ p, ∃ b, ∀ i, Same q (outputs b i) (x i)
  paths : ∀ b i j p,
    Nonempty (Grove.Branch (along L prior (slot b (some i),j)) p) ↔
      (lit (outputs b i) j).atCond p

variable {T : Program κ (Signal.key L)} {D : Plan T} {Y : Entries D}

theorem along_eq (D : Plan T) (j : Slots κ) :
    along L (compose (priorPlan D) (back _)) j =
      Grove.bits (labels 0) (Grove.moveTree (priorPlan D) (branchAt L j)) := by
  funext n u v
  rw [Grove.bits_project,branchAt,Grove.bits_project]
  unfold along relation
  rw [Grove.bits_project]
  rfl

theorem built [Nonempty I] [Nonempty (Origin κ)] [Nonempty (Layer (Board L))]
    [Nonempty D.Cond] (h : width 2 ≤ κ) (g : Applies L T)
    (v : Schedule.Recorded D Y) : Nonempty (Built κ L D.Cond) := by
  have j := priorWidth.trans h
  have cl := boardClosed (L := L) j
  have a := boardBounds (L := L) h
  have k := (g D).1
  refine ⟨⟨(layerBounds a cl).endStep k,compose (priorPlan D) (back _),
    exactAfter (sourceClosed j) (Prescription.over _) k,literals a cl D k,
    cohenProjection D,full Y,v.onto,?_⟩⟩
  intro b i y p
  rw [along_eq]
  exact (Grove.Exact.iff_branch (labels 0)).mp (branchValue g v b i y) p

end Singular.Signal.Adapt
end
