import SingularAdaptEntry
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
open Literal (test someIn implies signed entry listed numberTerm fixed totalM together allPairs branch onLevel allNodes after eventual initialM gap nextM emptyM readM witness fit pairing relate row column total chooseBit compareM orderM report points withMap locateM low goes CoversLevels Consistent toThrough node request bits pairM edgesM walk forBit output verify graph signed_truth member_sign two_imp four_imp guarded le_test natural_test eq_test or_test left_at right_at node_has)

variable {A : Built top book P}
  {c : Fin 3 → α}

theorem number_ok (g : α → Obj P) (n : ℕ) : On g (numberTerm α n) (Prescription.num n) := by
  have eq : Address.cast (Prescription.num n) = Packing.nat (FiniteHeight.Tower.inf 1) n := by
    apply rank_inj
    rw [Address.cast,Preparation.Batch.Arrays.index,Packing.lift_eq]
    simp [Prescription.num,Packing.nat]
  rw [On,eq]
  exact fun p => FiniteHeight.Raised.number_value (C := box α)
    (show 1 ≤ 2+1 by decide) (FiniteHeight.Tower.inf 1) g n p

theorem fixed_value (A : Built top book P) (m : LevelsAt g c)
    {a : α} {l : H₁} {x : Fin 4 → α} {n : Fin 4 → ℕ} (ha : g a = ground P (rank l))
    (k : ℕ) (hx : ∀ u, g (x u) = ground P (n u)) (j : Bool) :
    eval g (fixed c a k x j) =
      lit (BooleanTest.pull (see A) (Board.mark book l n k)) j := by
  refine Eq.trans ?_ (A.tests (.inr (l,n,k)) j)
  exact (((height_at ha).pair (number_ok g k)).triple (((number_at (hx 0)).pair
    (number_at (hx 1))).pair ((number_at (hx 2)).pair (number_at (hx 3)))) true).test A.bounds m j

theorem edge_eq (A : Built top book P) (m : LevelsAt g c)
    {a b x y : α} {u l : H₁} {k n : ℕ} (ha : g a = ground P (rank u))
    (hb : g b = ground P (rank l)) (hx : g x = ground P k) (hy : g y = ground P n) :
    eval g (edgeM c a b x y true) =
      BooleanTest.pull (see A) (edge (Board.names book) u l k n) :=
  (edge_value A.bounds m ha hb hx hy true).trans (A.tests (.inl (u,l,k,n)) true)

end Singular.Signal.Adapt.Check
end
