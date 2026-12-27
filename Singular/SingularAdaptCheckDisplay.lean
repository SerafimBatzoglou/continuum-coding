import SingularAdaptCheckLocate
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

def rows (P : Type) [Preorder P] [Nonempty P] : Coordinates P H₁ where
  point i := ground P (rank i)
  apart e := rank_inj (point_value e)

theorem rows_size (P : Type) [Preorder P] [Nonempty P] : modest (rows P) :=
  ⟨(mk_ord_toType _).le.trans enough,fun i => Packed.ground_packed big _
    ((lt_ord.mp (rank_lt i)).le.trans enough)⟩

theorem nat_size (P : Type) [Preorder P] [Nonempty P] : modest (Coordinates.nat P) :=
  ⟨mk_nat.le.trans big,fun i => Packed.ground_packed big _ ((Ordinal.card_le_card
    (Ordinal.natCast_lt_omega0 i).le).trans (Ordinal.card_omega0.le.trans big))⟩

theorem list_bound (h : a.card ≤ top) :
    ∃ d : Diagram.O, top.ord ≤ d ∧ a < d ∧ d.card ≤ top := by
  have l : (a+1).card ≤ top := by
    rw [Ordinal.card_add,Ordinal.card_one]
    exact (add_le_add h (one_lt_aleph0.le.trans big)).trans_eq (add_eq_self big)
  rcases le_total top.ord (a+1) with e|e
  · exact ⟨_,e,(show a < a + 1 from Order.lt_succ a),l⟩
  exact ⟨top.ord,le_rfl,((show a < a + 1 from Order.lt_succ a)).trans_le e,(card_ord _).le⟩

def Displays (Z : Obj P) (F : Diagram.O → Path P) (a : Diagram.O) :=
  (∀ x < top.ord, Literal.listed Z x = F x) ∧ Literal.listed Z a = F a

theorem display (F : Diagram.O → Path P) (h : a.card ≤ top) :
    ∃ z : Candidates top P, Displays z.val F a := by
  obtain ⟨d,k,l,e⟩ := list_bound h
  obtain ⟨z,x⟩ := ((point_size P e).prod ((rows_size P).prod (nat_size P))).write
    (fun v => F (Diagram.index d v.1).val v.2.1 v.2.2)
  have g (b : Diagram.O) (u : b < d) : Literal.listed z.val b = F b := by
    obtain ⟨i,r⟩ := (Diagram.index d).surjective ⟨b,u⟩
    funext j n
    have t : Literal.listed z.val (Diagram.index d i).val j n = F (Diagram.index d i).val j n :=
      congrFun x (i,j,n)
    rw [r] at t
    exact t
  exact ⟨z,fun _ m => g _ (m.trans_le k),g _ l⟩

theorem Displays.meaning (A : Built top book P) {Z : Obj P}
    (d : Displays Z (path (see A)) a) (ax : a.card ≤ top) (p : P) :
    Means (see A) (Literal.listed Z a) a p := by
  rw [d.2]
  exact path_exact _ (lt_ord.mpr (Order.lt_succ_iff.mpr ax)) _

theorem Displays.lower {F : Diagram.O → Path P} {Z : Obj P}
    (d : Displays Z F a) (l : b < top.ord) : Displays Z F b :=
  ⟨d.1,d.1 b l⟩

end Singular.Signal.Adapt.Check
end
