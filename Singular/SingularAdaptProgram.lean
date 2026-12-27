import SingularAdaptSchedule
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

abbrev Slots (κ : Cardinal.{0}) := Coord κ (Order.succ κ) × Bool
abbrev Origin (κ : Cardinal.{0}) := Source κ (Slots κ)
variable {L : Signal.Data I (Source κ (Slots κ))}

def root (L : Signal.Data I (Origin κ)) : Projection (Layer (Board L)) (Forest (Slots κ)) :=
  compose (back _) (compose (Board.head L) (trees _ _))

theorem rootClosed [Nonempty I] (h : width 1 ≤ κ) : (root L).ClosedOver ℵ₁ := by
  have u : (compose (Board.head L) (trees _ _)).ClosedOver ℵ₁ :=
    Projection.ClosedOver.comp (overTrees h) (Board.over L) (fun _ => rfl)
  exact Projection.ClosedOver.comp u (Prescription.over _) (fun _ => rfl)

def branchAt (L : Signal.Data I (Origin κ)) (j : Slots κ) :=
  Grove.moveTree (root L) (forest _ j)

def Applies (L : Signal.Data I (Origin κ)) (T : Program κ (Signal.key L)) :=
  ∀ D : Plan T, (priorPlan D).QuotientCC ℵ₁ ∧
    ∀ i b, Grove.Exact (Grove.moveTree (priorPlan D) (branchAt L (i,b))) (lit (D.sideValue i) b)

theorem program [Nonempty I] (h : width 2 ≤ κ) (L : Signal.Data I (Origin κ)) :
    ∃ T : Program κ (Signal.key L), Applies L T := by
  have l := priorWidth.trans h
  have cl := boardClosed (L := L) l
  have v := layerBounds (boardBounds h) cl
  have f := (Prescription.over _).closed cl
  have a := forestClosed (J := Slots κ)
  have c := rootClosed (L := L) l
  rw [← Arrays.first_card] at a c
  have good (j : Slots κ) := treeAt (height_reg 0) (c.closed a) (root L) (isTree j)
  have prod := productAt (height_reg 0) (height_strict (Nat.lt_succ_self 0)) a c (independent _)
  obtain ⟨T,g⟩ := program_at Grove.one_eq (branchAt L) (labels 0) good prod
    (NoLists.of_closed ((congrArg (fun β => ShortClosed β (Layer (Board L))) Arrays.first_card).mpr f))
    (v.low.pool 0 (Nat.zero_le _)) (Function.Embedding.refl (Slots κ)) (setup (Signal.key L))
    (Ix (Order.succ κ) × ℕ)
  exact ⟨T,fun D => ⟨(congrArg (priorPlan D).QuotientCC Arrays.first_card).mp (g D).1,
    (g D).2⟩⟩

end Singular.Signal.Adapt
end
