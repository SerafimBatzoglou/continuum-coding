import SingularAdaptNormalize
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open Singular.Wide.First (band bandSing bandCof baseLt step stepLt nextStep zeroStep reaches)
open StationaryName
open Diagram (O)
variable {n m : ℕ}

open SmallName Internal Language
open FiniteHeight.Template.Boolean (list_truth truth_sub)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open Sentence (Quiz Out stages trial)
variable [Nonempty P] {α : Type} {r : P} {q : Quiz → Obj P}

def levels (P : Type) [Preorder P] [Nonempty P] := family (lvl P)

def RightAt (q : Quiz → Obj P) (p : P) :=
  (∀ i, (stages q i =ᴮ lvl P i.val).atCond p) ∧
  (q (.inl .s) =ᴮ levels P).atCond p ∧ (q (.inl .k) =ᴮ ground P top.ord).atCond p

theorem RightAt.down (e : RightAt q p) (l : r ≤ p) : RightAt q r :=
  ⟨fun _ => Value.down _ l (e.1 _),Value.down _ l e.2.1,Value.down _ l e.2.2⟩

theorem calibrate (cap : Bounds top P)
    (ps : Packed top (q (.inl .s))) (g : (Sentence.Prepared q).atCond p)
    (no : NoExit (q (.inl .s)) p) : RightAt q p := by
  rw [Sentence.Prepared,inf_at,inf_at,inf_at,inf_at] at g
  obtain ⟨h,u,v,j,t⟩ := g
  have z : (q (.inl .o) =ᴮ lvl P 0).atCond p := by rw [level0]; exact h.1
  have a := advanceEq cap ps h no le_rfl h.2.1 u j z
  have b := advanceEq cap ps h no le_rfl u v t a
  refine ⟨?_,?_,normalize cap ps h no⟩
  · intro i
    fin_cases i
    · exact z
    · exact a
    exact b
  apply (Internal.eq_iff ..).mpr
  intro x r l
  rw [levels,family_mem]
  constructor
  · intro w s k
    exact only cap ps h no (k.trans l) (Value.down _ k w)
  intro w
  apply Value.regular
  intro s k
  obtain ⟨m,d,n,i⟩ := w s k
  exact ⟨m,d,mem_subst (eq_flip i) (eq_refl _ _)
    (Value.down _ (d.trans (k.trans l)) (contain cap ps h no n))⟩

theorem trial_value (e : α → Obj P) (Q : Quiz → α) (cap : Bounds top P)
    (sm : Packed top (e (Q (.inl .o)))) : truth (trial Q) e = Sentence.Prepared (e ∘ Q) := by
  rw [trial,t_and,guardValue _ _ _ _ _ cap sm]
  simp only [Sentence.Prepared,Ladder.advance,stepM,t_and,t_mem,truth_exists,list_truth,
    Language.Matrix.add_none,Language.Matrix.add_some,Function.comp_apply]
