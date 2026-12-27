import SingularAdaptLayer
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

open SmallName Language
open Prescription (Layer back label rows setup)
open Arrays (codes array)
open Iteration (Plan)
open Iteration.Prescribe
variable {X : Type} [LinearOrder I] [WellFoundedLT I]
    {C : Batch.Rows 0 (Layer P)}
    {T : Iteration.Trees (Bottom.Base (codes (array P) C) X) I}

theorem test (a : Bounds κ P) (cl : ShortClosed ℵ₁ P) (D : Plan T)
    (cc : (priorPlan D).QuotientCC ℵ₁) (j : Ix (height 1)) (b : Bool) :
    Arrays.test D.Cond (Arrays.tag j b) = pull (priorPlan D) (lit (C.key j) b) := by
  have q := layerBounds a cl
  have y := q.endStep cc
  refine le_antisymm ?_ (Arrays.requested y.low (array P) C
    (compose D.initial (Projection.left _ _)) j b)
  intro r g
  change (lit (C.key j) b).atCond ((priorPlan D).proj r)
  apply Value.regular
  intro p l
  by_contra! bad
  obtain ⟨w,t,z⟩ := (priorPlan D).lift _ _ l
  obtain ⟨s,d,x,m⟩ := Arrays.test_at.mp g w t
  rw [← Arrays.first_card] at cc
  exact Arrays.AtFirst.exclude (NoLists.of_closed (by rw [Arrays.first_card]; exact cl))
    (a.low.pool 1 le_rfl) (NoLists.of_closed
      ((congrArg (fun β => ShortClosed β (Layer P)) Arrays.first_card).mpr
        ((Prescription.over P).closed cl))) (q.low.pool 1 le_rfl)
    (q.low.pool 0 (Nat.zero_le _)) cc (Prescription.fixes D) x s
    (fun _ o => bad _ (o.trans (((priorPlan D).mono d).trans z))) m

variable {B : Signal.Addresses → Value P}
    {U : Iteration.Trees (Bottom.Base (setup B) X) I}

theorem literals (a : Bounds κ P) (cl : ShortClosed ℵ₁ P) (D : Plan U)
    [Nonempty D.Cond] (cc : (priorPlan D).QuotientCC ℵ₁) (u : Signal.Addresses) (b : Bool) :
    cert κ (Adjusted.Compiled.args D.Cond (label u b)) TestFormula.uniform =
      lit (pull (compose (priorPlan D) (back P)) (B u)) b := by
  have d := (layerBounds a cl).endStep cc
  rw [Adjusted.Compiled.uniform_value _ a.enough (d.low.collapsed 2 le_rfl)
    (d.collect _ le_rfl a.enough) (d.collect _ a.enough le_rfl),label]
  refine (test (C := rows fun v => pull (back P) (B v)) a cl D cc (Prescription.location u) b).trans ?_
  exact (congrArg (fun v => pull (priorPlan D) (lit v b))
    (Prescription.literal (fun v => pull (back P) (B v)) u)).trans
    (Table.pull_lit (priorPlan D) (pull (back P) (B u)) b)

end Singular.Signal.Adapt
end
