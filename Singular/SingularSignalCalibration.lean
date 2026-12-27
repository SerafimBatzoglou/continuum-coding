import SingularSignalConsequence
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

def Prepared (q : Quiz → Obj P) :=
  Ladder.main (q (.inl .o)) (q (.inl .s)) (q (.inl .k)) (q (.inl .u)) ⊓
    ((q (.inr false) ∈ᴮ q (.inl .s)) ⊓ ((q (.inr true) ∈ᴮ q (.inl .s)) ⊓
      (Ladder.advance (q (.inl .u)) (q (.inl .o)) (q (.inr false)) ⊓
       Ladder.advance (q (.inl .u)) (q (.inr false)) (q (.inr true)))))

def RightAt (q : Quiz → Obj P) (p : P) :=
  (∀ i, (stages q i =ᴮ lvl P i.val).atCond p) ∧
  (q (.inl .s) =ᴮ levels P).atCond p ∧ (q (.inl .k) =ᴮ ground P K.ord).atCond p

theorem RightAt.down (e : RightAt q p) (l : r ≤ p) : RightAt q r :=
  ⟨fun _ => Value.down _ l (e.1 _),Value.down _ l e.2.1,Value.down _ l e.2.2⟩

theorem calibrate (cap : Collects K P) (lev : FiniteLevels P)
    (ps : Packed K (q (.inl .s))) (g : (Prepared q).atCond p)
    (no : Ladder.NoExit (q (.inl .s)) p) : RightAt q p := by
  rw [Prepared,inf_at,inf_at,inf_at,inf_at] at g
  obtain ⟨h,u,v,j,t⟩ := g
  have z : (q (.inl .o) =ᴮ lvl P 0).atCond p := by rw [Ladder.level0]; exact h.1
  have a := Ladder.advanceEq cap lev ps h no le_rfl h.2.1 u j z
  have b := Ladder.advanceEq cap lev ps h no le_rfl u v t a
  refine ⟨?_,?_,Ladder.normalize cap lev ps h no⟩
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
    exact Ladder.only cap lev ps h no (k.trans l) (Value.down _ k w)
  intro w
  apply Value.regular
  intro s k
  obtain ⟨m,d,n,i⟩ := w s k
  exact ⟨m,d,mem_subst (eq_flip i) (eq_refl _ _)
    (Value.down _ (d.trans (k.trans l)) (Ladder.contain cap lev ps h no n))⟩

theorem trial_value (e : α → Obj P) (Q : Quiz → α) (cap : Collects K P)
    (sm : Packed K (e (Q (.inl .o)))) : truth (trial Q) e = Prepared (e ∘ Q) := by
  rw [trial,t_and,Ladder.guardValue _ _ _ _ _ cap sm]
  simp only [Prepared,Ladder.advance,stepM,t_and,t_mem,truth_exists,list_truth,
    Language.Matrix.add_none,Language.Matrix.add_some,Function.comp_apply]

end Singular.Signal.Sentence
end
