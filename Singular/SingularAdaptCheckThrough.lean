import SingularAdaptCheckLower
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

theorem point_modest (P : Type) [Preorder P] [Nonempty P] :
    modest (⟨fun u : Point => ground P (rank u),
      fun {_ _ _} e => rank_inj (point_value e)⟩ : Coordinates P Point) := by
  have l : base 1 ≤ top := (FiniteHeight.Tower.Syntax.first_eq.le).trans enough
  exact ⟨(mk_ord_toType _).le.trans l,fun u => Packed.ground_packed big _
    ((lt_ord.mp (rank_lt u)).le.trans l)⟩

theorem giveNodes (z : FiniteHeight.Tower.Eval.Through B p) :
    ∃ w : Candidates top P, goes w.val = Literal.node z := by
  obtain ⟨w,h⟩ := ((point_modest P).prod (point_modest P)).write (fun i => Literal.node z i.1 i.2)
  exact ⟨w,funext fun i => funext fun j => congrFun h (i,j)⟩

end Singular.Signal.Adapt.Check
end
