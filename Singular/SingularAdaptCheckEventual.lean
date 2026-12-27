import SingularAdaptCheckAllNodes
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

theorem after_iff (A : Built top book P) (h : LevelsAt g c)
    {L u : α} {l : H₁} {t : Fin 4 → α} {b : Fin 4 → Diagram.O}
    (hu : g u = ground P (rank l)) (ht : ∀ i, g (t i) = ground P (b i)) (k : ℕ) (j : Bool) :
    (eval g (Literal.after c L u t k j)).atCond p ↔
      From (see A) p (fun i => Literal.listed (g L) (b i)) k j l := by
  rw [Literal.after,forces_all (ranks enough) A.bounds.cap (one h)]
  have localAt (v : H₁) (r : P) :
      (truth (Language.Matrix.mem none (some u)).neg (add g (ground P (rank v)))).atCond r ↔
        l ≤ v := by
    rw [le_test (x := some u) (y := none) (g := add g (ground P (rank v)))
      (a := rank l) (b := rank v) hu rfl,← not_lt,Continuum.Index.rank_lt_rank,not_lt]
  simp only [imp_eq,imp,guarded _ _ _ (localAt _)]
  constructor
  · intro e q m v w n z
    exact (allNodes_iff (L := some L) (t := some ∘ t) (u := none) A (addLevels h (ground P (rank v))) (l := v) (b := b) rfl ht k j).mp (e v w) n q m z
  intro e v w
  apply (allNodes_iff (L := some L) (t := some ∘ t) (u := none) A (addLevels h (ground P (rank v))) (l := v) (b := b) rfl ht k j).mpr
  exact fun n q m z => e q m v w n z

theorem eventual_iff (A : Built top book P) (h : LevelsAt g c)
    {L : α} {t : Fin 4 → α} {b : Fin 4 → Diagram.O}
    (ht : ∀ i, g (t i) = ground P (b i)) (k : ℕ) (j : Bool) :
    (eval g (Literal.eventual c L t k j)).atCond p ↔
      Eventually (see A) p (fun i => Literal.listed (g L) (b i)) k j := by
  rw [Literal.eventual,forces_some (ranks enough) (one h)]
  unfold Eventually
  apply forall_congr'
  intro q
  apply forall_congr'
  intro l
  apply exists_congr
  intro v
  apply and_congr_right
  intro w
  apply exists_congr
  intro y
  exact after_iff (L := some L) (t := some ∘ t) (u := none) A (addLevels h (ground P (rank y))) (l := y) (b := b) rfl ht k j

end Singular.Signal.Adapt.Check
end
