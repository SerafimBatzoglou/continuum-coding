import SingularAdaptEdge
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

theorem pairs_iff (A : Built top book P) (h : LevelsAt g c)
    {L x : α} (z : g x = ground P a) :
    (eval g (allPairs c L x)).atCond p ↔
    ∀ u v : H₁, ∀ k n : ℕ, u ≤ v → ∀ q ≤ p,
      (Literal.listed (g L) a u k).atCond q → (Literal.listed (g L) a v n).atCond q →
        (edge (Board.names book) u v k n).atCond ((see A).proj q) := by
  unfold allPairs
  erw [forces_all (ranks enough) A.bounds.cap (one h)]
  apply forall_congr'
  intro u
  erw [forces_all (ranks enough) A.bounds.cap (one (addLevels h _))]
  apply forall_congr'
  intro v
  erw [forces_all nats A.bounds.cap (zero (addLevels (addLevels h _) _))]
  apply forall_congr'
  intro k
  erw [forces_all nats A.bounds.cap (zero (addLevels (addLevels (addLevels h _) _) _))]
  apply forall_congr'
  intro n
  exact together_iff A (addLevels (addLevels (addLevels (addLevels h _) _) _) _) (U := u) (V := v)
    (top' := k) (N := n) (a := a) z rfl rfl rfl rfl

theorem branch_iff (A : Built top book P) (h : LevelsAt g c)
    {L x : α} (z : g x = ground P a) :
    (eval g (Literal.branch c L x)).atCond p ↔ legal (see A) (Literal.listed (g L) a) p := by
  rw [Literal.branch,and_eq,inf_at,total_iff A.bounds.cap h z,pairs_iff A h z]
  exact ⟨fun e => ⟨e.1,fun u v l q m k n => e.2 u v k n l q m⟩,
    fun e => ⟨e.1,fun u v k n l q m => e.2 u v l q m k n⟩⟩

end Singular.Signal.Adapt.Check
end
