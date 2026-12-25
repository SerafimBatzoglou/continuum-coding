import Continuum.JointObstruction
import Continuum.JointIdeal
import Continuum.StageSets

/-! # The endpoint and every missing tag on the same order before the splitting stage -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation
open Cardinal FiniteHeight SmallName SmallName.Internal Template.Boolean Fol Iteration.Prescribe

variable {m : ℕ} {P : Type} [Preorder P] [Nonempty P]

open Limits Iteration.Final

theorem joint_endpoint (rules : Fact3) (club : StationaryName.Jech113a)
    (h : 3 ≤ m+2) (s : Prepared (m+1) 0) :
    let B := requested s.data.key
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Preserving P ∧ PairKnaster (ℵ_ 2) P ∧
      DenseSize (base (m+2)) P ∧ UniformAt B P ∧
      (∀ i ∉ B, ChangeAt P i) ∧ OutputAt m P ∧
      Semantics.stage h P .finish = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value P)) (overH (m+1) (Unified.sigma (m+2) h)) = ⊤ ∧
      (∀ j < m+2, boolean_realize_sentence (_root_.V (Value P)) (powerEq j (m+2)) = ⊤) ∧
      DefinesIdeal P h := by
  let B := requested s.data.key
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  obtain ⟨e,D,W,_,rel,kn,sz,pr,exactB,c,a,sat,pow⟩ := joint_sentence rules club h s
  have change (i) (miss : i ∉ B) := changes_joint rules s.arith.ch rel exactB miss
  obtain ⟨i,miss⟩ : ∃ i, i ∉ B := by_contra fun no => requested_proper s.data.key
    (Set.eq_univ_of_forall fun i => by_contra fun g => no ⟨i,g⟩)
  have o := (change i miss).obstruction
  refine ⟨D.Cond,_,_,pr,kn,sz,exactB,change,⟨c,o⟩,?_,sat,pow,
    ideal_of_levels pr.cards (cc_of_knaster regular_kappa.unct.le kn) h sat⟩
  rw [Semantics.stage,inf_eq_top_iff,inf_eq_top_iff]
  exact ⟨a,Semantics.witness_of o,sat⟩

end Continuum.Preparation
end
