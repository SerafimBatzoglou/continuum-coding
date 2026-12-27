import SingularAdaptCheckPair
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

variable {s k d x y L : α} {w u : Diagram.O}

variable {m z l t : α} {v : Diagram.O}

open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Through)
open Preparation (pathValue)
local notation "Point" => Points 1
variable {B : Bits 1 P} {Z : Obj P} {U V W Y : Point} {b₀ : Bool} {i₀ : Ix top}

theorem edges_iff (A : Built top book P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hd : g d = ground P (rank i₀)) (j : Bool) :
    (eval g (edgesM c L x d m j)).atCond p ↔ Consistent (bits A (g L) a i₀ j) (g m) p := by
  unfold edgesM Consistent
  erw [forces_all run_point A.bounds.cap (oneBase h)]
  apply forall_congr'
  intro u
  erw [forces_all run_point A.bounds.cap (oneBase (addLevels h _))]
  apply forall_congr'
  intro v
  erw [forces_all run_point A.bounds.cap (oneBase (addLevels (addLevels h _) _))]
  apply forall_congr'
  intro w
  erw [forces_all run_point A.bounds.cap (oneBase (addLevels (addLevels (addLevels h _) _) _))]
  apply forall_congr'
  intro y
  exact pair_value (x := (some (some (some (some x))))) (L := (some (some (some (some L)))))
    (d := (some (some (some (some d))))) (m := (some (some (some (some m)))))
    (y := (some (some (some none)))) (z := (some (some none))) (l := (some none)) (t := none)
    A (addLevels (addLevels (addLevels (addLevels h (ground P (rank u))) (ground P (rank v))) (ground P (rank w))) (ground P (rank y))) (a := a) (i₀ := i₀)
    (U := u) (V := v) (W := w) (Y := y) hx hd rfl rfl rfl rfl j

theorem walk_eq (A : Built top book P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hd : g d = ground P (rank i₀)) (j : Bool) :
    eval g (Literal.walk c L x d j) = pathValue (bits A (g L) a i₀ j) := by
  rw [Literal.walk,ex_eq]
  apply path_criterion
  intro m p
  rw [and_eq,inf_at]
  exact and_congr (row_levels A.bounds.cap (addLevels h m.val))
    (edges_iff (L := some L) (x := some x) (d := some d) (m := none)
      A (addLevels h m.val) hx hd j)

end Singular.Signal.Adapt.Check
end
