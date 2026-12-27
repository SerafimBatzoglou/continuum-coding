import SingularAdaptProgram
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

variable {T : Program κ (Signal.key L)} {D : Plan T} {Y : Entries D}

def cohenProjection (D : Plan T) :
    Projection D.Cond (Cohen.AddReals (Ix (Order.succ κ))) where
  proj p := p.val.base.2
  mono _ _ h := h.1.2
  lift p q l := by
    obtain ⟨r,k,d⟩ := D.initial.lift p (p.val.base.1,q) ⟨le_rfl,l⟩
    exact ⟨r,k,d.2⟩

theorem sideValue (g : Schedule.Recorded D Y) (b : Ix (Order.succ κ)) (i : Ix κ) :
    D.sideValue (slot b (some i)) = full Y b i := by
  rw [g.prefix_value]
  rfl

theorem branchValue (h : Applies L T) (g : Schedule.Recorded D Y)
    (b : Ix (Order.succ κ)) (i : Ix κ) (j : Bool) :
    Grove.Exact (Grove.moveTree (priorPlan D) (branchAt L (slot b (some i),j)))
      (lit (full Y b i) j) := by
  rw [← sideValue g b i]
  exact (h D).2 _ j

theorem slotSize (h : width 2 ≤ κ) : #(Slots κ) ≤ Order.succ κ := by
  have l := ((infinite 2).trans h).trans (Order.le_succ _)
  exact prod l (Iteration.Blocks.size l (Order.le_succ _)) (mk_le_aleph0.trans l)

theorem obtainPlan [Nonempty I] (h : width 2 ≤ κ) (i : #I ≤ 2 ^ κ)
    (L : Signal.Data I (Origin κ)) :
    ∃ T : Program κ (Signal.key L), Applies L T ∧
      ∃ D : Plan T, ∃ Y : Entries D, Schedule.Recorded D Y := by
  obtain ⟨T,t⟩ := program h L
  have a := layerBounds (boardBounds (L := L) h) (boardClosed (priorWidth.trans h))
  have d := preDensity (L := L) h i ((slotSize h).trans (Order.succ_le_iff.mpr (cantor κ)))
  exact ⟨T,t,schedule a d (fun D => (t D).1)⟩

end Singular.Signal.Adapt
end
