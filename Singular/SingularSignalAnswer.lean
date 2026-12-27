import SingularSignalReady
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Sentence
open Continuum Cardinal Language
variable {α : Type} {W : Type 1}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open SmallName Internal Value
open Diagram (Token limit book)
open Stage (Listed see)
open Literal (big enough cells levels)
open FiniteHeight.Template.Boolean (truth_sub list_truth)
open SmallName.Compiled (t_mem t_eq t_and t_neg)
open Ladder (lvl)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd)
open Iteration.Final (Same)
variable {P : Type} [Preorder P] [Nonempty P] {p r : P} {q : Quiz → Obj P}
  {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁} {A : Listed K limit (book ch) P}

variable {b x y w : Obj P} {i : Token}
open StationaryName (Name)

attribute [local irreducible] core

theorem finiteLevels (A : Listed K limit (book ch) P) : FiniteLevels P :=
  finite_uncollapsed fun κ _ => SingularProduct.keepsCard A.regulars κ


def Answers (f : Existential Input) (P : Type) [Preorder P] [Nonempty P] :=
  ∀ q : Quiz → Obj P, packed q → ∀ p : P,
    ∃ s ≤ p, ∃ y : Out → Candidates K P, (value f q (Subtype.val ∘ y)).atCond s

theorem good (f : Existential Input) (cap : Collects K P) (a : Answers f P) :
    Transfer.Answered P K (compile f) := by
  intro x p
  obtain ⟨s,d,y,m⟩ := a (Subtype.val ∘ x) (fun i => (x i).property) p
  refine ⟨s,d,y,?_⟩
  rw [value_eq f _ _ cap (x _).property]
  exact m

theorem answers (A : Listed K limit (book ch) P) (z : Exact (see A)) : Answers core P := by
  intro q u p
  have cap := A.cap.mono enough
  obtain ⟨r,l,h|h⟩ := casesAt (Prepared q) p
  · by_cases ex : ∃ f : Candidates K P, ∃ t ≤ r, (Ladder.exitValue (q (.inl .s)) f.val).atCond t
    · obtain ⟨f,t,d,g⟩ := ex
      exact ⟨t,d.trans l,fun _ => f,Literal.right_at (Literal.left_at g)⟩
    have no : Ladder.NoExit (q (.inl .s)) r := fun f m t d g => ex ⟨⟨f,m⟩,t,d,g⟩
    have e := calibrate cap (finiteLevels A) (u (.inl .s)) h no
    obtain ⟨s,k,y,m⟩ := ready A z e u ⟨q (.inl .k),u _⟩
    exact ⟨s,k.trans l,y,m⟩
  exact ⟨r,l,fun _ => ⟨q (.inl .k),u _⟩,Literal.left_at h⟩

theorem answered (A : Listed K limit (book ch) P) (z : Exact (see A)) :
    Transfer.Answered P K sigma := good core (A.cap.mono enough) (answers A z)

theorem overH (A : Listed K limit (book ch) P) (z : Exact (see A)) :
    truth sigma.relative (fun _ => SmallName.domain K P) = ⊤ :=
  Transfer.relative big (A.cap.mono enough) (answered A z)


end Singular.Signal.Sentence
end
