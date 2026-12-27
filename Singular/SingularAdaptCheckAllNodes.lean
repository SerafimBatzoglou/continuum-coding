import SingularAdaptCheckOnLevel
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

theorem allNodes_iff (A : Built top book P) (h : LevelsAt g c)
    {L u : α} {l : H₁} {t : Fin 4 → α} {b : Fin 4 → Diagram.O}
    (hu : g u = ground P (rank l)) (ht : ∀ i, g (t i) = ground P (b i)) (k : ℕ) (j : Bool) :
    (eval g (allNodes c L u t k j)).atCond p ↔
      ∀ n : Fin 4 → ℕ, ∀ q ≤ p, (∀ i, (Literal.listed (g L) (b i) l (n i)).atCond q) →
        (lit (Board.mark book l n k) j).atCond ((see A).proj q) := by
  let H (n : Fin 4 → ℕ) := ∀ q ≤ p, (∀ i, (Literal.listed (g L) (b i) l (n i)).atCond q) →
    (lit (Board.mark book l n k) j).atCond ((see A).proj q)
  have all : (∀ n, H n) ↔ ∀ i j k n, H ![i,j,k,n] := by
    refine ⟨fun e _ _ _ _ => e _,fun e n => ?_⟩
    have l : ![n 0,n 1,n 2,n 3] = n := by funext i; fin_cases i <;> rfl
    exact l ▸ e (n 0) (n 1) (n 2) (n 3)
  refine Iff.trans ?_ all.symm
  unfold allNodes
  erw [forces_all nats A.bounds.cap (zero h)]
  apply forall_congr'
  intro n₀
  erw [forces_all nats A.bounds.cap (zero (addLevels h _))]
  apply forall_congr'
  intro n₁
  erw [forces_all nats A.bounds.cap (zero (addLevels (addLevels h _) _))]
  apply forall_congr'
  intro n₂
  erw [forces_all nats A.bounds.cap (zero (addLevels (addLevels (addLevels h _) _) _))]
  apply forall_congr'
  intro n₃
  refine onLevel_iff (u := some (some (some (some u)))) (L := some (some (some (some L))))
    (t := some ∘ (some ∘ (some ∘ (some ∘ t))))
    (v := ![some (some (some none)),some (some none),some none,none]) A (addLevels (addLevels (addLevels (addLevels h (ground P n₀)) (ground P n₁)) (ground P n₂)) (ground P n₃)) (l := l)
    (b := b) (n := ![n₀,n₁,n₂,n₃]) hu ht ?_ k j
  intro i
  fin_cases i <;> rfl

end Singular.Signal.Adapt.Check
end
