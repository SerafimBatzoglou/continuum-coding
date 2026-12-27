import SingularAdaptCheckOrder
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

theorem report_iff (A : Built top book P) (e : Params g c s k)
    (ax : a.card ≤ top) (l : w ≤ top.ord) (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (Literal.report c s k L x d m)).atCond p ↔
      ∀ q ≤ p, ∃ r ≤ q, Report (see A) (Literal.listed (g L)) (Literal.listed (g L) a) a w
        (relate (g m) w a) r := by
  have dw := (Ordinal.card_le_card l).trans_eq (card_ord _)
  constructor
  · intro v q i
    have both := v
    rw [Literal.report,and_eq,inf_at,and_eq,inf_at] at both
    obtain ⟨r,j,b⟩ := (fit_eq (L := L) A e l hx hd).mp both.2.1 q i
    have z := Value.down (eval g (Literal.report c s k L x d m)) (j.trans i) v
    rw [Literal.report,and_eq,inf_at,test_eq,le_test hd hx,and_eq,inf_at,and_eq,inf_at,
      total_present A.bounds.cap dw ax hx hd,order_iff A e.correct ax dw hx hd] at z
    exact ⟨r,j,z.1,l,b,z.2.2⟩
  intro v
  apply Value.regular
  intro q i
  obtain ⟨r,j,t⟩ := v q i
  refine ⟨r,j,?_⟩
  rw [Literal.report,and_eq,inf_at,test_eq,le_test hd hx,and_eq,inf_at,and_eq,inf_at,
    total_present A.bounds.cap dw ax hx hd,order_iff A e.correct ax dw hx hd,fit_eq A e l hx hd]
  exact ⟨t.1,fun u o => ⟨u,le_rfl,t.2.2.1.down o⟩,t.2.2.2⟩

end Singular.Signal.Adapt.Check
end
