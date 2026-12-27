import SingularAdaptTransfer
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt.Apply
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Check (big cells)
open Sentence (Input Quiz Out args call core task compile sigma Prepared read call_comp checked
  read_value unique hit full value subset_shift)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {A : Built top book P}

variable {b x y w : Obj P} {i : Token}
open StationaryName (Name)

attribute [local irreducible] core

def Answers (f : Existential Input) (P : Type) [Preorder P] [Nonempty P] :=
  ∀ q : Quiz → Obj P, packed q → ∀ p : P,
    ∃ s ≤ p, ∃ y : Out → Candidates top P, (value f q (Subtype.val ∘ y)).atCond s

theorem good (f : Existential Input) (cap : Bounds top P) (a : Answers f P) :
    Transfer.Answered P top (compile f) := by
  intro x p
  obtain ⟨s,d,y,m⟩ := a (Subtype.val ∘ x) (fun i => (x i).property) p
  refine ⟨s,d,y,?_⟩
  rw [value_eq f _ _ cap (x _).property]
  exact m

theorem answers (A : Built top book P) (z : Exact (see A)) : Answers core P := by
  intro q u p
  have cap := A.bounds
  obtain ⟨r,l,h|h⟩ := casesAt (Prepared q) p
  · by_cases ex : ∃ f : Candidates top P, ∃ t ≤ r, (Ladder.exitValue (q (.inl .s)) f.val).atCond t
    · obtain ⟨f,t,d,g⟩ := ex
      exact ⟨t,d.trans l,fun _ => f,Literal.right_at (Literal.left_at g)⟩
    have no : NoExit (q (.inl .s)) r := fun f m t d g => ex ⟨⟨f,m⟩,t,d,g⟩
    have e := calibrate cap (u (.inl .s)) h no
    obtain ⟨s,k,y,m⟩ := ready A z e u ⟨q (.inl .k),u _⟩
    exact ⟨s,k.trans l,y,m⟩
  exact ⟨r,l,fun _ => ⟨q (.inl .k),u _⟩,Literal.left_at h⟩

theorem answered (A : Built top book P) (z : Exact (see A)) :
    Transfer.Answered P top sigma := good core A.bounds (answers A z)

theorem overH (A : Built top book P) (z : Exact (see A)) :
    truth sigma.relative (fun _ => SmallName.domain top P) = ⊤ :=
  relativeAt big A.bounds.cap (answered A z)


end Singular.Signal.Adapt.Apply
end
