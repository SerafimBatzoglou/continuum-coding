import SingularAdaptCheckNext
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

theorem read_value (A : Built top book P) (e : LevelsAt g c)
    {z t : α} (hx : g x = ground P a) (hy : g y = ground P b)
    (hz : g z = ground P w) (ht : g t = ground P u) (k : ℕ) (j : Bool) :
    (eval g (readM c L x y z t k j)).atCond p ↔
      Adapt.Read (see A) p (Literal.listed (g L) a) (Literal.listed (g L) b) (Literal.listed (g L) w)
        (Literal.listed (g L) u) k j := by
  have v : ∀ i : Fin 4, g (![x,y,z,t] i) = ground P (![a,b,w,u] i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    exact ht
  have m : (fun i => Literal.listed (g L) (![a,b,w,u] i)) =
      ![Literal.listed (g L) a,Literal.listed (g L) b,Literal.listed (g L) w,Literal.listed (g L) u] := by
    funext i
    fin_cases i <;> rfl
  rw [readM,eventual_iff A e v,m]
  rfl

theorem witness_iff (A : Built top book P) (e : Params g c s k)
    (l : w ≤ top.ord) (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (Literal.witness c s k L x d)).atCond p ↔
    ∀ q ≤ p, ∃ r ≤ q, ∃ b, NextOf b w ∧
      Adapt.Read (see A) r (Literal.listed (g L) a) (Literal.listed (g L) b) (Literal.listed (g L) a)
        (Literal.listed (g L) a) 3 true := by
  have m := (Ordinal.card_le_card l).trans_eq (card_ord _)
  rw [Literal.witness,forces_some (initial m) hd]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro h
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  simp only [and_eq,test_eq,inf_at]
  have n (b : Iio w) := next_value (e.up (ground P b.val)) l
    (show b.val < w from b.property) (y := none) (d := some d) rfl hd r
  have f (b : Iio w) := read_value (L := some L) (x := some x) (y := none)
    (z := some x) (t := some x) (p := r) A (addLevels e.correct (ground P b.val))
    (a := a) (b := b.val) (w := a) (u := a) hx rfl hx hx 3 true
  constructor
  · rintro ⟨b,i,j⟩
    exact ⟨b.val,(n b).mp i,(f b).mp j⟩
  rintro ⟨b,i,j⟩
  let v : Iio w := ⟨b,i.2.2.1⟩
  exact ⟨v,(n v).mpr i,(f v).mpr j⟩

end Singular.Signal.Adapt.Check
end
