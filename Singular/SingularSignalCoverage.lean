import SingularSignalUniqueness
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

def DenseCheck (f : Existential Input) (B : Token → Name K P) (q : Quiz → Obj P) (p : P) :=
  ∀ (i : Token) (b x : Obj P), (b =ᴮ ground P (rank i)).atCond p →
    (x ⊆ᴮ q (.inl .k)).atCond p → (∀ j, Same p (cells x j) (B i j)) →
    ∃ r ≤ p, ∃ w : Candidates K P, (checked f q b x w.val).atCond r

theorem denseCheck (A : Listed K limit (book ch) P) (z : Exact (see A)) (e : RightAt q p) :
    DenseCheck core A.outputs q p :=
  fun _ _ _ l h m => check_dense A z e l h m

omit [Nonempty P] in
theorem cellAgreement {X Y : Name K P} (p : P) (e : X = Y) (j : Continuum.Index K) :
    Same p (X j) (Y j) := by
  subst Y
  exact fun _ _ => Iff.rfl

theorem covered {f : Existential Input} {B : Token → Name K P} (t : Function.Surjective B)
    (e : DenseCheck f B q p) (h : (x ⊆ᴮ q (.inl .k)).atCond p) :
    ∃ r ≤ p, ∃ b w : Candidates K P, (checked f q b.val x w.val).atCond r := by
  obtain ⟨i,l⟩ := t (cells x)
  let u : Candidates K P := ⟨ground P (rank i),Packed.ground_packed big (rank i) (Literal.less i)⟩
  obtain ⟨r,k,j⟩ := e i u.val x (eq_refl u.val p) h (cellAgreement p l.symm)
  exact ⟨r,k,u,j⟩

end Singular.Signal.Sentence
end
