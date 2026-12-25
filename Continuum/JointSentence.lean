import Continuum.JointClauses

/-! # The closed membership sentence on the joint forcing before the splitting stage -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation LevelTree
open StationaryName Blocks Final

variable {B : Set Mu} {X I J : Type} [LinearOrder I] {L : J → LevelTree ℵ₁}
    {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J}
    {D : Plan (groundTrees (WithCohen B X) e pick)}
variable {m n : ℕ}

open scoped Flypitch bSet
open SmallName.Internal Fol FiniteHeight

theorem joint_sentence (rules : Fact3) (club : Jech113a) (height : 3 ≤ n+2)
    (h : Prepared (n+1) 0) :
    let B := requested h.data.key
    let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
    ∃ e : ∀ j, Numbered (Tower.Eval.asBottom h.data.family j), ∃ D : Plan (JointTrees B e),
      ∃ W : Entries D, Writes D W ∧ (firstProjection D).QuotientCC ℵ₁ ∧
        PairKnaster (ℵ_ 2) D.Cond ∧ DenseSize (base (n+2)) D.Cond ∧ Preserving D.Cond ∧
        UniformAt B D.Cond ∧ Clauses n D.Cond ∧ Tower.Full.assertions D.Cond n = ⊤ ∧
        boolean_realize_sentence (_root_.V (Value D.Cond))
          (overH (n+1) (Unified.sigma (n+2) height)) = ⊤ ∧
        (∀ j < n+2, boolean_realize_sentence (_root_.V (Value D.Cond)) (powerEq j (n+2)) = ⊤) := by
  let B := requested h.data.key
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  have hi : 2 ≤ n+1 := by omega
  obtain ⟨e,D,W,w,rel,kn,sz,pr,exactF,c,s,eq⟩ := joint_output rules club hi h
  have cc := cc_of_knaster regular_kappa.unct.le kn
  have cl := all_points (firstProjection D) A.shortClosed rel cc
  have val := Values.realizes cl cc.collects hi
  exact ⟨e,D,W,w,rel,kn,sz,pr,exactF,c,s,
    Template.Boolean.closed_of_levels (finite_uncollapsed pr.cards)
      (cc.collects.mono (FiniteHeight.mono hi)) val c,eq⟩

end Continuum.Iteration.Prescribe
end
