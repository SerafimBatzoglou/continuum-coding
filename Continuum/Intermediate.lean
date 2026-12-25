module

public import Continuum.OrdinalTest
public import Continuum.SmallPreservation
public import Continuum.ClauseTruth

/-! # Final order in the model of the splitting functions -/

@[expose] public section
noncomputable section
namespace Continuum.Preparation.Segment
open Cardinal Set LevelTree FiniteHeight Iteration
open FiniteHeight.Tower.Eval (asBottom)
open StationaryName BooleanTest

variable {n : ℕ} (S : Segment (n+1) 1)

/-- Use only the two-valued law of the splitting functions in the
intermediate model. All conclusions use the same combined order. -/
theorem final_order (height : 2 ≤ n+1) (club : Jech113a)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (pow : 2 ^ base (n+1) = base (n+1+1))
    (indep : Independent ℵ₀ (S.trees 1 le_rfl S.le))
    (norm : ∀ j, (S.trees 1 le_rfl S.le j).Normal)
    {x : A.ArrayName (requested S.key) Unit} (law : x.Law) :
    ∃ e : ∀ j, Numbered (asBottom S.family j), ∃ D : Plan (Final.Family (x.eval law) e),
      CCC D.Cond ∧ DenseSize (base (n+1+1)) D.Cond ∧ Final.Clauses n D.Cond ∧
      (∀ i, Eval.ordinalTest D.Cond i = Value.const _ (i ∈ requested S.key)) ∧
      (Large.Inamdar23 → Large.Inamdar29 →
        ∀ δ, Large.Supercompact δ → base (n+1) < δ ∧ Large.Survives δ D.Cond) := by
  obtain ⟨e,D,X,r,c⟩ := S.assemble height club ch pow indep norm
    (A.ArrayName.injective law) (A.ArrayName.decoded law)
  refine ⟨e,D,r.ccc,r.dense,c,fun i => ?_,fun inaccessible small δ h =>
    ⟨Large.finite (inaccessible _ h) _,Large.final_order inaccessible small h r⟩⟩
  rw [Eval.remove_rep]
  exact Eval.exact_value _ _ fun p => r.named p i

end Continuum.Preparation.Segment
end
