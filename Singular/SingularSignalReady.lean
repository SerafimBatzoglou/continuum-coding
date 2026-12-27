import SingularSignalSingle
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

theorem attach (f : Existential Input) (c z a w x u : Candidates K P)
    (j : (z.val ⊆ᴮ q (.inl .o)).atCond p) (k : ((z.val ∈ᴮ q (.inl .collection))ᶜ).atCond p)
    (h : (hit f q a.val w.val).atCond p) (m : (full f q x.val u.val).atCond p)
    (v : (unique f q).atCond p) :
    (value f q (Subtype.val ∘ reply c z a w x u)).atCond p := by
  simp only [value,Function.comp_apply,reply,Sum.elim_inl,Sum.elim_inr,Transfer.reply,
    Bool.false_eq_true,ite_false,ite_true]
  exact Literal.right_at (Literal.right_at ⟨⟨j,k⟩,h,m,v⟩)

attribute [local irreducible] core

theorem ready (A : Listed K limit (book ch) P) (z : Exact (see A)) (e : RightAt q p)
    (h : packed q) (c : Candidates K P) :
    ∃ r ≤ p, ∃ y : Out → Candidates K P, (value core q (Subtype.val ∘ y)).atCond r := by
  obtain ⟨a,ha⟩ := Diagram.newReals A ⟨q (.inl .collection),h _⟩
  obtain ⟨r,l,b,w,h₁⟩ := hitDense A z e c
  obtain ⟨s,k,x,u,h₂⟩ := fullDense A z (e.down l) (h _) c
  have zero : (q (.inl .o) =ᴮ lvl P 0).atCond s := (e.down (k.trans l)).1 0
  rw [Ladder.level0] at zero
  have sub := subset_shift (x := a.val) (eq_flip zero) (ha s).1
  have ht := Value.down (hit core q b.val w.val) k h₁
  exact ⟨s,k.trans l,reply c a b w x u,
    attach core c a b w x u sub (ha s).2 ht h₂ (uniqueAt A z (e.down (k.trans l)) h)⟩


end Singular.Signal.Sentence
end
