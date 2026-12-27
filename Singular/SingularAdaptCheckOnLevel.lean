import SingularAdaptCheckBranch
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

theorem or_eq (f h : Existential α) : eval g (f.or h) = eval g f ⊔ eval g h :=
  cert_or _ _ _

theorem onLevel_iff (A : Built top book P) (h : LevelsAt g c)
    {L u : α} {l : H₁} {t v : Fin 4 → α} {b : Fin 4 → Diagram.O} {n : Fin 4 → ℕ}
    (hu : g u = ground P (rank l)) (ht : ∀ i, g (t i) = ground P (b i))
    (hv : ∀ i, g (v i) = ground P (n i)) (k : ℕ) (j : Bool) :
    (eval g (onLevel c L u t v k j)).atCond p ↔
      ∀ q ≤ p, (∀ i, (Literal.listed (g L) (b i) l (n i)).atCond q) →
        (lit (Board.mark book l n k) j).atCond ((see A).proj q) := by
  simp only [onLevel,or_eq,entry_at (ht _) hu (hv _),fixed_value A h hu k hv j,← Table.pull_lit]
  let r i := Literal.listed (g L) (b i) l (n i)
  let w := BooleanTest.pull (see A) (lit (Board.mark book l n k) j)
  refine (four_imp (r 0) (r 1) (r 2) (r 3) w).trans ?_
  constructor
  · exact fun e q m f => e q m (f 0) (f 1) (f 2) (f 3)
  intro e q m f₀ f₁ f₂ f₃
  apply e q m
  intro i
  fin_cases i
  · exact f₀
  · exact f₁
  · exact f₂
  exact f₃

end Singular.Signal.Adapt.Check
end
