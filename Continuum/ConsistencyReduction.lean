import Continuum.SupercompactSentence

/-! # Refutation reductions for the three theories in §11 -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Relative
open Cardinal Language SmallName SmallName.Internal Value bSet Fol
open Preparation StationaryName Large
open Values (Jech32 Jech615)
open Template Raised Raised.ListAt

variable {P : Type} [Preorder P] [Nonempty P] {m n : ℕ}

/-- ZFC plus the existence of a supercompact cardinal. -/
def first : SentTheory L_ZFC := insert largeAxiom ZFC

/-- A particular definition suffices for the existential assertion.
The reverse direction works for every choice of the definition. -/
def second (m : ℕ) (φ : Existential Bool) : SentTheory L_ZFC :=
  insert (witness m φ) first

def third (h : 3 ≤ n+2) : SentTheory L_ZFC := insert (assertion h) first

def joint (h : 3 ≤ n+2) : SentTheory L_ZFC :=
  insert (witness (n+1) (segments h)) (third h)

theorem restrict {T S : SentTheory L_ZFC} (inc : T ⊆ S) (c : S.is_consistent) :
    T.is_consistent :=
  fun bad => c (weakening' (Set.image_mono inc) bad)

theorem forget_second (e : ∃ φ, (second m φ).is_consistent) : first.is_consistent := by
  obtain ⟨φ,c⟩ := e
  exact restrict (Set.subset_insert _ _) c

theorem forget_third {h : 3 ≤ n+2} : (third h).is_consistent → first.is_consistent :=
  restrict (Set.subset_insert _ _)

theorem project {h : 3 ≤ n+2} (c : (joint h).is_consistent) :
    (∃ φ, (second (n+1) φ).is_consistent) ∧ (third h).is_consistent :=
  ⟨⟨segments h,restrict (Set.insert_subset_insert (Set.subset_insert _ _)) c⟩,
    restrict (Set.subset_insert _ _) c⟩

def Valid (P : Type) [Preorder P] [Nonempty P] (T : SentTheory L_ZFC) :=
  all_forced_in ⊤ (_root_.V (Value P)) T

theorem Valid.add {T : SentTheory L_ZFC} {f : sentence L_ZFC} (v : Valid P T)
    (b : boolean_realize_sentence (_root_.V (Value P)) f = ⊤) : Valid P (insert f T) := by
  refine le_iInf fun g => le_iInf fun hg => ?_
  rcases Set.mem_insert_iff.mp hg with rfl|hg
  · exact b.ge
  exact le_trans v (iInf₂_le g hg)

theorem Valid.consistent {T : SentTheory L_ZFC} (v : Valid P T) : T.is_consistent :=
  consis_of_exists_bmodel (S := _root_.V (Value P)) v

/-- The two new closed sentences are forced without a large cardinal.
The same order carries the first theory whenever its extra axiom holds
in the ground. No existence of a supercompact is inferred from consistency. -/
theorem reduction (h : 3 ≤ n+2) (cb : Jech32) (mc : Jech615)
    (rule : Batch.Fact3Over) (club : Jech113aOver) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Nontrivial (Value P) ∧
      Valid P (insert (witness (n+1) (segments h)) (insert (assertion h) ZFC)) ∧
      (Inamdar23 → InamdarClosed → HasLarge → Valid P (joint h)) := by
  obtain ⟨P,_,_,c⟩ := force_all h cb mc rule club
  have z : Valid P ZFC := models P
  refine ⟨P,_,_,inferInstance,(z.add c.sigma).add (closed_good c),?_⟩
  rintro a b ⟨δ,d⟩
  exact ((z.add (large_value a b d c.size)).add c.sigma).add (closed_good c)

/-- The contradiction step of Jech, Set Theory, pp. 218–219.
A refutation of the joint theory refutes the ground hypothesis.
The passage between metatheories is the external relative consistency rule. -/
theorem refute (h : 3 ≤ n+2) (cb : Jech32) (mc : Jech615)
    (rule : Batch.Fact3Over) (club : Jech113aOver) (a : Inamdar23) (b : InamdarClosed)
    (bad : ¬ (joint h).is_consistent) : ¬ HasLarge := by
  obtain ⟨P,_,_,_,_,valid⟩ := reduction h cb mc rule club
  exact fun d => bad (valid a b d).consistent

end Continuum.FiniteHeight.Relative
end
