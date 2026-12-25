import Continuum.ReservedBranches
import Continuum.LargeKnaster
import Continuum.BottomRow

/-! # Preserving the upper branch pattern through the combined order -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation LevelTree
open StationaryName Blocks Final

variable {B : Set Mu} {X I J : Type} [LinearOrder I] {L : J → LevelTree ℵ₁}
    {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J}
    {D : Plan (groundTrees (WithCohen B X) e pick)}
variable {m n : ℕ}

theorem knaster_base (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    PairKnaster (ℵ_ 2) (WithCohen B X) := by
  have kn : PairKnaster (ℵ_ 2) (CodingOrder B) := by
    intro U f big
    obtain ⟨s,sz,h⟩ := PairKnaster.prod (A.pairKnaster ch) (large_q ch)
      (fun i => ((f i).first,(f i).part)) big
    refine ⟨s,sz,?_⟩
    intro i hi j hj
    obtain ⟨w,l,k⟩ := h i hi j hj
    exact Combined.compatible_min ⟨w.1,l.1,k.1⟩ ⟨w.2,l.2,k.2⟩
  intro U f big
  exact PairKnaster.prod kn (large_cohen ch (mk_le_aleph0.trans aleph0_lt_aleph_one.le)) f big

theorem knaster_total (D : Plan (groundTrees (WithCohen B X) e pick))
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : PairKnaster (ℵ_ 2) D.Cond :=
  large_plan D ch (knaster_base ch)

open FiniteHeight in
theorem stable_upper {R : Type} [Preorder R] (kn : PairKnaster (ℵ_ 2) R)
    (S : Segment m 1) (h : 2 ≤ m) (extra : S.Extra h)
    (i : ℕ) (l : 1 < i) (u : i ≤ m) (b : FiniteHeight.Index m) :
    branchValue R (S.trees i l.le u b) = Value.const _ (S.trees i l.le u b).HasBranch := by
  have kn' : PairKnaster (base 2) R := by rw [show base 2 = ℵ_ 2 by simp [base]]; exact kn
  apply Value.ext
  intro p
  constructor
  · intro a
    obtain ⟨q,_,⟨br⟩⟩ := a p le_rfl
    rcases (show 2 ≤ i by omega).eq_or_lt with eq|lt
    · subst i
      by_contra no
      have miss := mt (S.pattern 1 le_rfl u b).mpr no
      exact br.excluded (S.split _ _ _ _) (kn'.product_cc (extra _ miss))
    · have reg : RegularHeight (base i) := by
        cases i with
        | zero => omega
        | succ k => exact Tower.regular k
      exact br.ground_of_cc (cc_of_knaster (Tower.inf _) kn') (Tower.inf _) reg (strict lt)
  · exact fun f q _ => ⟨q,le_rfl,⟨BranchDecisions.of_ground q f⟩⟩

theorem wide_cc {R : Type} [Preorder R] {μ ν : Cardinal.{0}} (cc : ChainCondition μ R)
    (l : μ ≤ ν) : ChainCondition ν R := fun f => cc.many f (l.trans_eq (mk_ord_toType _).symm)

theorem scheduled_size (B : Set Mu) (height : 2 ≤ m)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    #(WithCohen B (Output m × ℕ)) ≤ length m := by
  have inf := (Final.regular m).unct.le
  have le : (ℵ_ 2 : Cardinal.{0}) ≤ length m := by
    simpa [FiniteHeight.base,length] using FiniteHeight.mono (show 2 ≤ m+1 by omega)
  exact ListName.prod inf ((coding_size B ch).trans le)
    (ListName.cohen inf (ListName.prod inf (mk_ord_toType _).le (mk_le_aleph0.trans inf))
      (mk_le_aleph0.trans inf))

end Continuum.Iteration.Prescribe
end
