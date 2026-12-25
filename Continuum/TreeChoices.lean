module

public import Continuum.NodeNames
public import Continuum.CardinalSteps

/-! # Arbitrary prefix choices and arbitrary numbered tree names in Theorem B -/

@[expose] public section
noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set BooleanTest Value Preparation

variable {B : Set Mu} {I X : Type} [LinearOrder I] [WellFoundedLT I]
    {x : A.ArrayName B Unit}

theorem arbitrary (law : x.Law) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (N : Nodes.Pairs (Base (x.eval law) X) I)
    (choose : ∀ i : I, ∀ S : Rules (Nodes.numbered N), Value (Stage S (Iio i))) :
    ∃ D : Plan (Nodes.numbered N),
      (∀ i, D.sideBefore i = choose i (prior D.terms (Iio i))) ∧
      (∀ i, ∃ F : Map (Nodes.Step D i) (D.Prefix (Iic i)),
        ∃ G : Map (D.Prefix (Iic i)) (Nodes.Step D i),
          Function.LeftInverse G F ∧ Function.RightInverse G F) ∧
      (D.initial.QuotientCC ℵ₁ →
        (∀ j, Eval.ordinalTest D.Cond j = Value.const _ (j ∈ B)) ∧
        (Fact3 → Uncollapsed D.Cond)) := by
  obtain ⟨D,eq⟩ := Plan.realize_sides choose
  refine ⟨D,eq,fun i => ?_,fun cc => ?_⟩
  · let F := (D.fromDecided i).hom.comp (Nodes.labels D i).hom
    let G := (Nodes.numbers D i).hom.comp (D.toDecided i).hom
    refine ⟨F,G,fun a => ?_,fun b => ?_⟩
    · change (Nodes.numbers D i).read ((D.toDecided i).read
        ((D.fromDecided i).read ((Nodes.labels D i).read a))) = _
      rw [D.read_step,Nodes.read_labels]
    · change (D.fromDecided i).read ((Nodes.labels D i).read
        ((Nodes.numbers D i).read ((D.toDecided i).read b))) = _
      rw [Nodes.read_numbers,D.read_decided]
  · have base : ChainCondition ℵ₁ (Base (x.eval law) X) :=
      cc_of_knaster aleph0_lt_aleph_one.le (Q.pairKnaster.prod Cohen.pairKnaster)
    exact ⟨fun j => (Eval.remove_rep ..).trans ((second law ch).2.2.2 X I _ D cc j),
      fun rules => ccc_all rules (ChainCondition.ccc_iff.mp
        ((D.initial.quotient_iff regular_mu base).mp cc))⟩

end Continuum.Iteration.Prescribe
end
