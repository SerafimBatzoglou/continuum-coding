import SingularAdaptUniqueness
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

def DenseCheck (f : Existential Input) (B : Token → Name top P) (q : Quiz → Obj P) (p : P) :=
  ∀ (i : Token) (b x : Obj P), (b =ᴮ ground P (rank i)).atCond p →
    (x ⊆ᴮ q (.inl .k)).atCond p → (∀ j, Same p (cells x j) (B i j)) →
    ∃ r ≤ p, ∃ w : Candidates top P, (checked f q b x w.val).atCond r

theorem denseCheck (A : Built top book P) (z : Exact (see A)) (e : RightAt q p) :
    DenseCheck core A.outputs q p :=
  fun _ _ _ l h m => check_dense A z e l h m

omit [Nonempty P] in
theorem cellAgreement {X Y : Name top P} (p : P) (e : X = Y) (j : Continuum.Index top) :
    Same p (X j) (Y j) := by
  subst Y
  exact fun _ _ => Iff.rfl

theorem covered (A : Built top book P) (z : Exact (see A)) (e : RightAt q p)
    (h : (x ⊆ᴮ q (.inl .k)).atCond p) :
    ∃ r ≤ p, ∃ b w : Candidates top P, (checked core q b.val x w.val).atCond r := by
  obtain ⟨s,a,i,l⟩ := A.onto (cells x) p
  let u : Candidates top P := ⟨ground P (rank i),Packed.ground_packed big (rank i) (Check.less i)⟩
  obtain ⟨r,k,j⟩ := denseCheck A z (e.down a) i u.val x (eq_refl u.val s)
    (Value.down _ a h) (fun j t b => (l j t b).symm)
  exact ⟨r,k.trans a,u,j⟩

end Singular.Signal.Adapt.Apply
end
