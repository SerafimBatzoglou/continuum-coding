import SingularAdaptCheckReport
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

def modest {J : Type} (C : Coordinates P J) :=
  #J ≤ top ∧ ∀ j, Packed top (C.point j)

theorem point_size (P : Type) [Preorder P] [Nonempty P] (h : a.card ≤ top) :
    modest (Literal.points P a) :=
  ⟨(mk_toType _).le.trans h,fun i => Packed.ground_packed big _
    ((Ordinal.card_le_card (show (Diagram.index a i).val < a from
      (Diagram.index a i).property).le).trans h)⟩

theorem modest.prod {J N : Type} {C : Coordinates P J} {D : Coordinates P N}
    (e : modest C) (f : modest D) : modest (C.prod D) := by
  refine ⟨?_,fun i => Packed.pair big (e.2 i.1) (f.2 i.2)⟩
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' e.1 f.1).trans_eq (mul_eq_self big)

theorem modest.write {J : Type} {C : Coordinates P J} (e : modest C) (f : J → Value P) :
    ∃ z : Candidates top P, C.trace z.val = f :=
  ⟨⟨_,C.packed_write big e.1 e.2 f⟩,C.trace_write f⟩

theorem realize_map (A : Built top book P) (h : a.card ≤ top) :
    ∃ z : Candidates top P, relate z.val (widthAt a) a = mapping (see A) a := by
  have v := valid (a := a) (lt_ord.mpr (Order.lt_succ_iff.mpr h))
  have m : (widthAt a).card ≤ top := (Ordinal.card_le_card v.small).trans h
  let f (x y : Diagram.O) := BooleanTest.pull
    (Iteration.Prescribe.compose (see A) (Board.head book)) (table a x y)
  obtain ⟨z,e⟩ := ((point_size P m).prod (point_size P h)).write
    (fun i => f (Diagram.index (widthAt a) i.1).val (Diagram.index a i.2).val)
  refine ⟨z,?_⟩
  funext x y p
  apply propext
  have g (l : x < widthAt a) (k : y < a) : Literal.pairing z.val x y = f x y := by
    obtain ⟨i,b⟩ := (Diagram.index (widthAt a)).surjective ⟨x,l⟩
    obtain ⟨j,c⟩ := (Diagram.index a).surjective ⟨y,k⟩
    have t : Literal.pairing z.val (Diagram.index (widthAt a) i).val (Diagram.index a j).val =
        f (Diagram.index (widthAt a) i).val (Diagram.index a j).val := congrFun e (i,j)
    rw [b,c] at t
    exact t
  change x < widthAt a ∧ y < a ∧ (Literal.pairing z.val x y).atCond p ↔
    x < widthAt a ∧ y < a ∧ (f x y).atCond p
  exact and_congr_right fun l => and_congr_right fun k => by rw [g l k]

end Singular.Signal.Adapt.Check
end
