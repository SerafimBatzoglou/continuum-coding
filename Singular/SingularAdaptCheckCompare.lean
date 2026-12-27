import SingularAdaptCheckTotal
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

theorem choose_iff (h : g z = ground P u) (e : g t = ground P v)
    (f : Bool → Existential α) :
    (eval g (chooseBit z t f)).atCond p ↔ (eval g (f (decide (u < v)))).atCond p := by
  rw [chooseBit,and_eq,inf_at,imp_eq,imp_eq,imp,imp,
    guarded _ _ _ (natural_test h e),guarded _ _ _ (le_test e h)]
  by_cases a : u < v
  · simp [a,a.not_ge]
  simp [a,le_of_not_gt a]

theorem compare_value (A : Built top book P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hy : g y = ground P b) (hz : g z = ground P u)
    (hl : g l = ground P w) (ht : g t = ground P v) :
    (eval g (compareM c L x m y z l t)).atCond p ↔
      ∀ q ≤ p, (Literal.pairing (g m) b u).atCond q → (Literal.pairing (g m) w v).atCond q →
       Adapt.Read (see A) q (Literal.listed (g L) a) (Literal.listed (g L) b) (Literal.listed (g L) w)
         (Literal.listed (g L) a) 4 (decide (u < v)) := by
  rw [compareM,imp_eq,imp_eq,imp,imp,two_imp,truth_link,truth_link,hy,hz,hl,ht]
  simp only [choose_iff hz ht,read_value A h hx hy hl hx,Literal.pairing]

end Singular.Signal.Adapt.Check
end
