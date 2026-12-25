import Continuum.OrdinalParameters
import Continuum.MixedIteration

/-! # Theorem B with both ordinal parameters named over the first forcing -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation

variable {B : Set Mu} {X I : Type} [LinearOrder I] [WellFoundedLT I]
    {T : Trees (WithCohen B X) I}

open scoped Flypitch bSet
open SmallName.Internal bSet

abbrev Inputs (B : Set Mu) (a b : Ordinal.{0}) :=
  b.ToType → Bool → TreeInput (WithCohen B a.ToType)

abbrev treePlan {a b : Ordinal.{0}} (N : Inputs B a b) :=
  Plan (Nodes.numbered (number N))

abbrev SideNames {a b : Ordinal.{0}} (N : Inputs B a b) :=
  ∀ i : b.ToType, ∀ S : Rules (Nodes.numbered (number N)), Value (Iteration.Stage S (Iio i))

def Implements {a b : Ordinal.{0}} {N : Inputs B a b} (D : treePlan N) (f : SideNames N) :=
  (∀ i, D.sideBefore i = f i (prior D.terms (Iio i))) ∧
    ∀ i, ∃ F : Map (Nodes.Step D i) (D.Prefix (Iic i)),
      ∃ G : Map (D.Prefix (Iic i)) (Nodes.Step D i),
        Function.LeftInverse G F ∧ Function.RightInverse G F

/-- The first generic chooses the size of the Cohen product and the
ordinal length. Both must be fixed before the second generic. The tree
pairs are product names and the decisions are arbitrary prefix names.
Only the selected part of each iteration is required to be ccc. -/
theorem named_lengths (rules : Fact3) (B : Set Mu)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
    #(A.SplitOrder B) ≤ ℵ_ 2 ∧ ShortClosed ℵ₁ (A.SplitOrder B) ∧
    PairKnaster (ℵ_ 2) (A.SplitOrder B) ∧ Uncollapsed (A.SplitOrder B) ∧
    #(FinitePart (A.VertexSet B)) ≤ ℵ_ 2 ∧ knaster (splitLabels (tag B)) = ⊤ ∧
    #(CodingOrder B) ≤ ℵ_ 2 ∧ Uncollapsed (CodingOrder B) ∧ UniformAt B (CodingOrder B) ∧
    ∀ x y : Obj (A.SplitOrder B), ordinalValue x = ⊤ → ordinalValue y = ⊤ →
      ∃ (J : Type) (C : ChoiceName (A.SplitOrder B) J) (u v : J → Ordinal.{0}),
        (∀ j, C.value j ≤ (x =ᴮ ground _ (u j)) ⊓ (y =ᴮ ground _ (v j))) ∧
        ∀ (N : ∀ j, Inputs B (u j) (v j)) (f : ∀ j, SideNames (N j)),
          ∃ D : ∀ j, treePlan (N j), (∀ j, Implements (D j) (f j)) ∧
            (∀ p : A.SplitOrder B, ∃ r : Mixture C D, (mixFirst C D).proj r ≤ p) ∧
            (∀ r : Mixture C D, ((x =ᴮ ground _ (u r.idx)) ⊓
              (y =ᴮ ground _ (v r.idx))).atCond ((mixFirst C D).proj r)) ∧
            ((∀ j, (selectedTail (D j) (C.value j)).QuotientCC ℵ₁) →
              ChainCondition (ℵ_ 2) (Mixture C D) ∧ Uncollapsed (Mixture C D) ∧
              UniformAt B (Mixture C D)) := by
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  obtain ⟨size,cl,k,u,sz,h,s,w,bare,all⟩ := full_prescription rules B ch
  refine ⟨size,cl,k,u,sz,h,s,w,bare,?_⟩
  intro x y hx hy
  obtain ⟨J,C,a,b,eq⟩ := decide_parameters x y hx hy
  refine ⟨J,C,a,b,eq,?_⟩
  intro N f
  choose D sides steps _ using fun j =>
    (all (a j).ToType).2.2 (b j).ToType (N j) (f j)
  refine ⟨D,fun j => ⟨sides j,steps j⟩,active_dense C D,
    fun r => eq r.idx _ r.cond.property,?_⟩
  intro cc
  have rel := mix_quotient C D cc
  exact ⟨split_cc ch rel,all_preserved ch rel rules,mixed_exact C D ch cc⟩

end Continuum.Iteration.Prescribe
end
