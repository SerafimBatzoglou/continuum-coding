import TheoremA

/-! # A formal consistency consequence in Lean

This is a use of soundness for the Flypitch calculus in Lean's metatheory.
The two mathematical clauses of Theorem A are already in TheoremA.verified.
-/
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.TheoremA
open Tower SmallName SmallName.Internal Fol

/-- ZFC with the generated sentence relativized to the specified H, and
all the corresponding internal cardinal equalities. -/
noncomputable def target (n : ℕ) (h : 3 ≤ n) : SentTheory L_ZFC :=
  insert (overH (n-1) (Executable.generate n h))
    (ZFC ∪ Set.range fun j : Fin n => powerEq j.val n)

/-- A single nontrivial Boolean model of the entire target theory. -/
theorem jointModel (n : ℕ) (h : 3 ≤ n) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
      (⊥ : Value R) < ⊤ ∧ all_forced_in ⊤ (_root_.V (Value R)) (target n h) := by
  obtain ⟨_,R,ord,ne,sat,powers⟩ := verified n h
  refine ⟨R,ord,ne,bot_lt_top,le_iInf fun f => le_iInf fun hf => ?_⟩
  rcases Set.mem_insert_iff.mp hf with rfl | z | ⟨j,rfl⟩
  · exact sat.ge
  · exact le_trans (models R) (iInf₂_le f z)
  · exact (powers j.val j.isLt).ge

/-- No derivation of a contradiction from this explicit theory in Flypitch. -/
theorem consistent (n : ℕ) (h : 3 ≤ n) : (target n h).is_consistent := by
  obtain ⟨R,ord,ne,_,m⟩ := jointModel n h
  exact consis_of_exists_bmodel (S := _root_.V (Value R)) m

theorem consistentThree : (target 3 le_rfl).is_consistent :=
  consistent 3 le_rfl

#check jointModel
#check consistent
#check consistentThree
#print axioms jointModel
#print axioms consistent
#print axioms consistentThree
end Continuum.FiniteHeight.TheoremA
