import SingularAdaptEvents
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt.Check
open Continuum Cardinal Value Set SmallName Internal Language
open Language.Matrix (add)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd rank_inj)
open BooleanTest (lit)
local notation "Ix" => Continuum.Index
local notation "H₁" => Continuum.Index ℵ₁
local notation "Mat" => Language.Matrix
variable {P : Type} [Preorder P] [Nonempty P] {α β : Type} {I : Type*} {g : α → Obj P}
    {p q : P} {a b : Ordinal.{0}} {i j : α}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Address (box edgeM)
open Diagram (Present number)
open Literal (test someIn implies signed entry listed numberTerm fixed totalM together allPairs branch onLevel allNodes after eventual initialM gap nextM emptyM readM witness fit pairing relate row column total chooseBit compareM orderM report points withMap locateM low goes CoversLevels Consistent toThrough node request pairM edgesM walk forBit output verify graph signed_truth member_sign two_imp four_imp guarded le_test natural_test eq_test or_test left_at right_at node_has)

variable {A : Built top book P}
  {c : Fin 3 → α}

theorem zero {g : α → Obj P} {c : Fin 3 → α} (h : LevelsAt g c) :
    g (c 0) = ground P Ordinal.omega0 := by
  have e : g (c 0) = ground P (ℵ₀ : Cardinal.{0}).ord := h 0
  rw [e,ord_aleph0]

theorem one (h : LevelsAt g c) : g (c 1) = ground P (ℵ₁ : Cardinal.{0}).ord := by
  have e : g (c 1) = ground P (FiniteHeight.base 1).ord := by
    rw [← Preparation.Batch.Grove.one_eq]
    exact h 1
  rw [e,FiniteHeight.Tower.Syntax.first_eq]

theorem oneBase (h : LevelsAt g c) : g (c 1) = ground P (FiniteHeight.base 1).ord := by
  rw [FiniteHeight.Tower.Syntax.first_eq,one h]

theorem addLevels (h : LevelsAt g c) (x : Obj P) : LevelsAt (add g x) (some ∘ c) :=
  fun i => h i

theorem forces_all {e : I → Ordinal.{0}} (r : Runs a e) (cap : CollectsAt top P)
    (h : g i = ground P a) {f : Existential (Option α)} :
    (eval g (.all i f)).atCond p ↔ ∀ u, (eval (add g (ground P (e u))) f).atCond p := by
  rw [r.all cap h,all_at]

theorem forces_some {e : I → Ordinal.{0}} (r : Runs a e) (h : g i = ground P a)
    {f : Existential (Option α)} :
    (eval g (someIn i f)).atCond p ↔ ∀ q ≤ p, ∃ t ≤ q, ∃ u,
      (eval (add g (ground P (e u))) f).atCond t := by
  rw [r.some h,some_at]
  rfl

end Singular.Signal.Adapt.Check
end
