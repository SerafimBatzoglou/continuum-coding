import SingularAdaptForces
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

theorem total_iff (cap : CollectsAt top P) (h : LevelsAt g c)
    {L x : α} (z : g x = ground P a) :
    (eval g (totalM c L x)).atCond p ↔ ∀ u : H₁, ∀ q ≤ p, ∃ t ≤ q, ∃ n,
      (Literal.listed (g L) a u n).atCond t := by
  rw [totalM,forces_all (ranks enough) cap (one h)]
  apply forall_congr'
  intro u
  erw [forces_some nats (zero (addLevels h _))]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro l
  apply exists_congr
  intro t
  apply and_congr_right
  intro m
  apply exists_congr
  intro n
  rw [entry_at (g := add (add g (ground P (rank u))) (ground P n)) (x := some (some x))
    (y := some none) (z := none) (a := a) (n := n) (u := u) z rfl rfl]
  rfl

theorem together_iff (A : Built top book P) (h : LevelsAt g c)
    {L x u v k n : α} {U V : H₁} {top' N : ℕ} (z : g x = ground P a)
    (hu : g u = ground P (rank U)) (hv : g v = ground P (rank V))
    (hk : g k = ground P top') (hn : g n = ground P N) :
    (eval g (Literal.together c L x u v k n)).atCond p ↔
      (U ≤ V → ∀ q ≤ p, (Literal.listed (g L) a U top').atCond q → (Literal.listed (g L) a V N).atCond q →
        (edge (Board.names book) U V top' N).atCond ((see A).proj q)) := by
  have l (r : P) : (truth (Language.Matrix.mem v u).neg g).atCond r ↔ U ≤ V := by
    rw [le_test hu hv,← not_lt,Continuum.Index.rank_lt_rank,not_lt]
  rw [Literal.together,imp_eq,imp,guarded _ _ _ l]
  apply imp_congr_right
  intro _
  change (cert top g _).atCond p ↔ _
  rw [cert_or,cert_or]
  change (eval g (Literal.entry L x u k false) ⊔ (eval g (Literal.entry L x v n false) ⊔
    eval g (edgeM c u v k n true))).atCond p ↔ _
  rw [entry_at z hu hk,entry_at z hv hn,edge_eq A h hu hv hk hn]
  exact two_imp ..

end Singular.Signal.Adapt.Check
end
