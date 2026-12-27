import SingularAdaptCheckPaths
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

abbrev bits (A : Built top book P) (L : Obj P) (a : Diagram.O) (i : Ix top) (j : Bool) :=
  decode (see A) (Literal.listed L) (Literal.listed L a) i j

theorem requested (A : Built top book P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hd : g d = ground P (rank i₀))
    (hy : g y = ground P (rank U)) (hz : g z = ground P (rank V)) (j : Bool) (r : Fin 3) :
    (eval g (Literal.request c L x d y z j r)).atCond p ↔
      (bits A (g L) a i₀ j r U V).atCond p := by
  rw [Literal.request,read_value A h hx hd hy hz,bits,decode_at]

theorem pair_value (A : Built top book P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hd : g d = ground P (rank i₀)) (hy : g y = ground P (rank U))
    (hz : g z = ground P (rank V)) (hl : g l = ground P (rank W))
    (ht : g t = ground P (rank Y)) (j : Bool) :
    (eval g (pairM c L x d m y z l t j)).atCond p ↔
    ∀ q ≤ p, (goes (g m) U V).atCond q → (goes (g m) W Y).atCond q →
      (bits A (g L) a i₀ j 2 V U).atCond q ∧ (U = W → V = Y) ∧
      (U < W → (bits A (g L) a i₀ j 1 V Y).atCond q) := by
  rw [pairM,imp_eq,imp_eq,imp,imp,two_imp,truth_link,truth_link,hy,hz,hl,ht]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  rw [and_eq,inf_at,requested A h hx hd hz hy,and_eq,inf_at,imp_eq,imp_eq,imp,imp,
    guarded _ _ _ (eq_test hy hl),guarded _ _ _ (natural_test hy hl),test_eq,eq_test hz ht,
    requested A h hx hd hz ht,Continuum.Index.rank_lt_rank,rank_inj.eq_iff,rank_inj.eq_iff]

end Singular.Signal.Adapt.Check
end
