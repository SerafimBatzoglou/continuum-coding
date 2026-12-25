import Continuum.JointSentence
import Continuum.SuccessorIdeal

/-! # The ideal on the joint order over the prepared ground -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation
open Cardinal FiniteHeight SmallName SmallName.Internal Template.Boolean Fol Iteration.Prescribe

variable {m : ℕ} {P : Type} [Preorder P] [Nonempty P]

theorem ideal_of_levels (pr : Uncollapsed P) (cc : ChainCondition (ℵ_ 2) P) (h : 3 ≤ m+2)
    (sat : boolean_realize_sentence (_root_.V (Value P))
      (overH (m+1) (Unified.sigma (m+2) h)) = ⊤) : DefinesIdeal P h := by
  have hi : 2 ≤ m+1 := by omega
  have t (p : P) := sigma_ideal_of_levels (finite_uncollapsed pr)
    (cc.collects.mono (FiniteHeight.mono hi)) h (p := p) (le_top.trans sat.ge) le_rfl
  exact fun x => ⟨Value.ext fun p => (t p x).1,Value.ext fun p => (t p x).2⟩

theorem joint_ideal (rules : Fact3) (club : StationaryName.Jech113a)
    (h : 3 ≤ m+2) (s : Prepared (m+1) 0) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), PairKnaster (ℵ_ 2) P ∧ Uncollapsed P ∧
      boolean_realize_sentence (_root_.V (Value P)) (overH (m+1) (Unified.sigma (m+2) h)) = ⊤ ∧
      (∀ j < m+2, boolean_realize_sentence (_root_.V (Value P)) (powerEq j (m+2)) = ⊤) ∧
      DefinesIdeal P h ∧ (Large.Inamdar23 → Large.Inamdar29 →
        ∀ δ, Large.Supercompact δ → base (m+1) < δ ∧ Large.Survives δ P) := by
  let _ := nonempty_of_closed (P := A.SplitOrder (requested s.data.key))
    aleph0_lt_aleph_one.le A.shortClosed
  obtain ⟨e,D,W,_,_,kn,_,pr,_,_,_,sat,pow⟩ := joint_sentence rules club h s
  exact ⟨D.Cond,_,_,kn,pr.cards,sat,pow,
    ideal_of_levels pr.cards (cc_of_knaster regular_kappa.unct.le kn) h sat,
    fun a b δ d => ⟨Large.finite (a _ d) _,pr.large a b δ d⟩⟩

end Continuum.Preparation
end
