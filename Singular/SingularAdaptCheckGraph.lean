import SingularAdaptCheckOutput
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

open Iteration.Final (Same)
variable {r : Token}

theorem less (r : Token) : (rank r).card ≤ top :=
  Order.lt_succ_iff.mp (lt_ord.mp (rank_lt r))

theorem sound (A : Built top book P) (e : Params g c s k)
    (hx : g x = ground P (rank r)) (h : (eval g (Literal.verify c s k L x y)).atCond p) :
    Accepts (see A) (Literal.listed (g L)) (Literal.listed (g L) (rank r)) (rank r) (cells (g y)) p := by
  rw [Literal.verify,and_eq,inf_at,and_eq,inf_at,output_iff A e hx] at h
  exact ⟨lower_sound A e h.1,locate_sound A e (less r) hx h.2.1,h.2.2⟩

theorem proper (A : Built top book P) (valid : Exact (see A))
    (e : Params g c s k) (hx : g x = ground P (rank r))
    (v : Displays (g L) (path (see A)) (rank r))
    (t : ∀ i, Same p (cells (g y) i) (A.outputs r i)) :
    (eval g (Literal.verify c s k L x y)).atCond p := by
  have u := lower_ok A valid e v p
  have j := located A valid e (less r) hx v p
  rw [Literal.verify,and_eq,inf_at,and_eq,inf_at,output_iff A e hx]
  refine ⟨u,j,fun i b q l w => ?_⟩
  have z := side_iff valid (lower_sound A e u) (locate_sound A e (less r) hx j) i b
  exact (z q l).mpr (Diagram.side_congr (t i) b l w)

theorem graph_exact (A : Built top book P) (valid : Exact (see A))
    (e : Params g c s k) (hx : g x = ground P (rank r)) :
    (eval g (Literal.graph c s k x y)).atCond p ↔ ∀ i, Same p (cells (g y) i) (A.outputs r i) := by
  rw [Literal.graph,ex_eq,some_at]
  constructor
  · intro h
    apply (graph_iff valid).mp
    intro q l
    obtain ⟨u,j,w,b⟩ := h q l
    exact ⟨u,j,_,_,sound (L := none) (x := some x) (y := some y) A (e.up w.val) hx b⟩
  intro h q l
  obtain ⟨w,v⟩ := display (path (see A)) (less r)
  exact ⟨q,le_rfl,w,proper (L := none) (x := some x) (y := some y)
    A valid (e.up w.val) hx v (fun i t m => h i t (m.trans l))⟩

end Singular.Signal.Adapt.Check
end
