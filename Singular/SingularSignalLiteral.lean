import SingularSignalSites
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Prescription
open Continuum Cardinal Value Set Preparation Preparation.Batch
open BooleanTest StationaryName Iteration.Prescribe
open Preparation.Batch.Arrays
local notation "height" => Continuum.Preparation.Batch.height
local notation "Ix" => Continuum.Index
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

open SmallName Language Language.Assembly
open Preparation.Batch.Dense
open Iteration (Plan)
open Preparation.Bottom (Base)
variable {κ τ : Cardinal.{0}}

/-- The formula from the paper, with its original ordinal arguments,
works at any larger hereditary height, including singular predecessors. -/
theorem atHeight [Nonempty R] (cap : Collects ℵ₁ R) (h : ℵ_ 2 ≤ κ) (j : Mu) :
    cert κ (Compiled.args R j) TestFormula.uniform = BooleanTest.Eval.test R j := by
  have g := cap.mono Size.aleph12
  rw [← cert_eq _ ((aleph0_le_aleph _).trans h) (g.mono h),← BooleanTest.Eval.remove_rep,
    ← Compiled.test_in_V_of_bound g]
  exact (guard_in (Compiled.args R j) TestFormula.formula Bit.k rfl Packing.bk g _
    (fun _ m => top_unique fun q _ => m.in_domain Packing.bk g h q)).trans
    (guard_in (Compiled.args R j) TestFormula.formula Bit.k rfl Packing.bk g _
      (fun _ _ => rfl)).symm

def setup (B : Signal.Addresses → Value P) :=
  codes (array P) (rows fun u => pull (back P) (B u))

variable [LinearOrder I] [WellFoundedLT I]
    {B : Signal.Addresses → Value P}
    {T : Iteration.Trees (Base (setup B) X) I}

theorem read (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (cl : ShortClosed ℵ₁ P) (k : PairKnaster (_root_.Order.succ ℵ₁) P)
    (D : Plan T) (cc : (priorPlan D).QuotientCC ℵ₁)
    (u : Signal.Addresses) (b : Bool) :
    BooleanTest.Eval.test D.Cond (label u b) =
      lit (pull (compose (priorPlan D) (back P)) (B u)) b := by
  unfold label
  refine (correct (C := rows fun v => pull (back P) (B v)) ch cl k D cc (location u) b).trans ?_
  exact (congrArg (fun v => pull (priorPlan D) (lit v b))
    (literal (fun v => pull (back P) (B v)) u)).trans
    (Table.pull_lit (priorPlan D) (pull (back P) (B u)) b)

theorem finalKey (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (cl : ShortClosed ℵ₁ P) (k : PairKnaster (_root_.Order.succ ℵ₁) P)
    (D : Plan T) [Nonempty D.Cond] (cc : (priorPlan D).QuotientCC ℵ₁)
    {S : Set D.Cond} [Nonempty S] (d : ∀ x, ∃ y ∈ S, y ≤ x)
    (cap : Collects ℵ₁ S) (h : ℵ_ 2 ≤ κ) (u : Signal.Addresses) (b : Bool) :
    cert κ (Compiled.args S (label u b)) TestFormula.uniform =
      lit (pull (compose (restrict (priorPlan D) d) (back P)) (B u)) b := by
  rw [atHeight cap h,Stage.testDown d,read ch cl k _ cc,Table.pull_lit]
  rfl

end Singular.Signal.Prescription
end
