import SingularAdaptBind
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
open Literal (test someIn implies signed entry listed numberTerm fixed totalM together allPairs branch onLevel allNodes after eventual initialM gap nextM emptyM readM witness fit pairing relate row column total chooseBit compareM orderM report points withMap locateM low goes CoversLevels Consistent toThrough node request bits pairM edgesM walk cells forBit output verify graph signed_truth member_sign two_imp four_imp guarded le_test natural_test or_eq eq_test or_test left_at right_at node_has)

theorem entry_eq (L x y z : α) (j : Bool) (hy : Packed top (g y)) (hz : Packed top (g z)) :
    eval g (Literal.entry L x y z j) =
      lit (bSet.pair (g x) (bSet.pair (g y) (g z)) ∈ᴮ g L) j := by
  rw [Literal.entry,ex_eq]
  simp only [and_eq,test_eq,truth_pair,signed_truth,truth_link,Language.Matrix.add_some,Language.Matrix.add_none]
  apply le_antisymm
  · apply iSup_le
    intro w p h
    exact member_sign (pair_of_eq (eq_refl _ _) h.1) j h.2
  · exact le_iSup_of_le (⟨_,Packed.pair big hy hz⟩ : Candidates top P)
      (fun p m => ⟨eq_refl _ _,m⟩)

theorem entry_at {L x y z : α} {u : H₁} {n : ℕ}
    (b : g x = ground P a) (c : g y = ground P (rank u)) (d : g z = ground P n) (j : Bool) :
    eval g (Literal.entry L x y z j) = lit (Literal.listed (g L) a u n) j := by
  have hy : Packed top (g y) := by
    rw [c]
    exact Packed.ground_packed big _ ((lt_ord.mp (rank_lt u)).le.trans enough)
  have hz : Packed top (g z) := by
    rw [d]
    exact Packed.ground_packed big _ ((Ordinal.card_le_card (Ordinal.natCast_lt_omega0 n).le).trans
      (Ordinal.card_omega0.le.trans big))
  rw [entry_eq _ _ _ _ _ hy hz,b,c,d]
  rfl

end Singular.Signal.Adapt.Check
end
