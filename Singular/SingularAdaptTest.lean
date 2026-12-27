import SingularAdaptAddress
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

open Address (Expr variableAt box atom pair triple sign twice cards cast)
open FiniteHeight (base Points Context mono)
open FiniteHeight.Tower FiniteHeight.Tower.Syntax
open FiniteHeight.Values (pointAt at_rank)
open SmallName Internal Language Language.Assembly
open Prescription (Place)
variable [Nonempty P] {α : Type} {g : α → Obj P} {u v : Expr α} {x y : Points 1}

def LevelsAt (g : α → Obj P) (c : Fin 3 → α) :=
  ∀ n : Fin 3, g (c n) = ground P (height n.val).ord

theorem tested (a : Bounds κ P) {c : Fin 3 → α} (h : LevelsAt g c)
    (k : Place) (b : Bool) (v : Has g u (tag (cast k,b))) :
    cert κ g (Address.test c u) =
      cert κ (Adjusted.Compiled.args P (Arrays.tag k b)) TestFormula.uniform := by
  have inner := a.collect _ le_rfl a.enough
  have outer := a.collect _ a.enough le_rfl
  have cov := a.low.collapsed 2 le_rfl
  rw [Address.test,Batch.guarded _ _ _ (h 2) (infinite 2) (height_le 2) a.enough cov inner outer,
    Adjusted.Compiled.uniform_value _ a.enough cov inner outer,
    ← Adjusted.Compiled.uniform_value _ le_rfl cov inner inner]
  let m := fun z => coord (show 1 ≤ 2 by decide) (u.pts z)
  let f := bitArgs (((cards c) 1 (by decide)).keep m).slot
    (((cards c) 2 le_rfl).keep m).slot ((box α).known m).slot
  have he : Language.Matrix.add g (pointAt P (tag (cast k,b))) ∘ f =
      Adjusted.Compiled.args P (Arrays.tag k b) := by
    funext i
    cases i with
    | m =>
      exact (h 1).trans
        (congrArg (fun ρ : Cardinal.{0} => ground P ρ.ord) (Grove.one_eq.trans first_eq))
    | k => exact h 2
    | index => exact FiniteHeight.Values.index_arg _
  apply Value.ext
  intro p
  simp only [Address.computed,FiniteHeight.Tower.Syntax.test]
  rw [(v p).use]
  change (cert _ _ (TestFormula.uniform.rename f)).atCond _ ↔ _
  rw [cert_rename,he]

end Singular.Signal.Adapt
end
