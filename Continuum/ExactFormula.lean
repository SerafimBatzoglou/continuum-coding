import Continuum.TreeValues
import Continuum.SetForcing

/-! # The same membership formula on Q and after the allowed further forcing -/

noncomputable section
namespace Continuum
open Cardinal Set Preparation SmallName SmallName.Compiled Language

namespace Iteration.Prescribe
open BooleanTest
variable {B : Set Mu} {P : Type} [Preorder P] [Nonempty P]

def UniformAt (B : Set Mu) (P : Type) [Preorder P] [Nonempty P] : Prop :=
  ∀ (χ : Cardinal.{0}), ℵ_ 3 ≤ χ → ∀ i,
    existsIn (args P i) TestFormula.uniform (hereditary χ) = Value.const P (i ∈ B)

theorem uniform_iff (ccc : CCC P) : UniformAt B P ↔ ExactAt B P := by
  constructor
  · intro h i
    exact (test_eq ccc le_rfl i).symm.trans (h _ le_rfl i)
  · exact fun h _ hχ i => (test_eq ccc hχ i).trans (h i)

theorem uniform_ground : UniformAt B Unit ↔ FormulaAt B :=
  (uniform_iff (fun _ _ => Set.to_countable _)).trans exact_iff

/-- The second forcing is constructed from the rich array in the
intermediate universe. One order works for all the further choices. -/
theorem prescribe_uniform (rules : Fact3) (s : Intermediate B Unit) :
    ∃ z : A.VertexSet B → Mu → Mu,
      #(OrderQ z) ≤ ℵ_ 2 ∧ PairKnaster ℵ₁ (OrderQ z) ∧
      Uncollapsed (OrderQ z) ∧ UniformAt B (OrderQ z) ∧
      ∀ (X I : Type) [LinearOrder I] [WellFoundedLT I]
        (N : I → Bool → TreeInput (Base z X))
        (choose : ∀ i : I, ∀ S : Rules (Nodes.numbered (number N)), Value (Iteration.Stage S (Iio i))),
        ∃ D : Plan (Nodes.numbered (number N)),
          (∀ i, D.sideBefore i = choose i (prior D.terms (Iio i))) ∧
          (∀ i, ∃ F : Map (Nodes.Step D i) (D.Prefix (Iic i)),
            ∃ G : Map (D.Prefix (Iic i)) (Nodes.Step D i),
              Function.LeftInverse G F ∧ Function.RightInverse G F) ∧
          (D.initial.QuotientCC ℵ₁ → CCC D.Cond ∧ Uncollapsed D.Cond ∧ UniformAt B D.Cond) := by
  obtain ⟨z,sz,kn,card,bare,extend⟩ := prescribe rules s
  have cc := ChainCondition.ccc_iff.mp (cc_of_knaster aleph0_lt_aleph_one.le kn)
  refine ⟨z,sz,kn,card,(uniform_iff cc).mpr bare,?_⟩
  intro X I _ _ N choose
  obtain ⟨D,h,iso,k⟩ := extend X I N choose
  refine ⟨D,h,iso,?_⟩
  intro rel
  have base : ChainCondition ℵ₁ (Base z X) :=
    cc_of_knaster aleph0_lt_aleph_one.le (kn.prod Cohen.pairKnaster)
  have final := ChainCondition.ccc_iff.mp ((D.initial.quotient_iff regular_mu base).mp rel)
  exact ⟨final,(k rel).1,(uniform_iff final).mpr (k rel).2⟩

end Iteration.Prescribe

theorem Limits.single_uniform (rules : Fact3) {z : Kappa → Mu → Mu}
    (inj : Function.Injective z) (small : Limits.Few z) (i : Mu) :
    #(Q (Limits.single z i)) ≤ ℵ_ 2 ∧ Limits.Knaster (Q (Limits.single z i)) ∧
      Uncollapsed (Q (Limits.single z i)) ∧
      ∀ χ : Cardinal.{0}, ℵ_ 3 ≤ χ →
        existsIn (args (Q (Limits.single z i)) i) TestFormula.uniform (hereditary χ) = ⊤ := by
  obtain ⟨sz,k,h⟩ := Limits.force_single inj small i
  exact ⟨sz,k,ccc_all rules k.ccc,fun χ hχ => (test_eq k.ccc hχ i).trans h⟩

namespace FiniteHeight.Tower.Full
open Iteration.Final
variable {P : Type} [Preorder P] [Nonempty P]

def membershipKey (χ : Cardinal.{0}) (y : Points 1 → Value P) :=
  ⨅ l, reads (y l) fun b =>
    existsIn (args P (Syntax.mu (tag (l,b)))) TestFormula.uniform (hereditary χ)

theorem membershipKey_eq (ccc : CCC P) {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ)
    (y : Points 1 → Value P) : membershipKey χ y = keyTest y := by
  simp only [membershipKey,keyTest,BooleanTest.Full.test_eq,Compiled.test_eq ccc hχ]

end FiniteHeight.Tower.Full
end Continuum
end
