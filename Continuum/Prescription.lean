module

public import Continuum.Rich
public import Continuum.LevelBijections
public import Continuum.StageTruth

/-! # The two stages of the prescription with no carried graph choices -/

@[expose] public section
noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value BooleanTest Preparation
open Language TestFormula Hereditary Assembly

variable {B : Set Mu} {P : Type} [Preorder P]

def Intermediate (B : Set Mu) (P : Type) [Preorder P] :=
  Enumerates P ℵ₀ ℵ₁ ∧ ∃ x : A.ArrayName B P, x.Rich

def ExactAt (B : Set Mu) (P : Type) [Preorder P] :=
  ∀ i, Eval.ordinalTest P i = Value.const P (i ∈ B)

def FormulaAt (B : Set Mu) :=
  ∀ (χ : Cardinal.{0}) (hχ : ℵ_ 3 ≤ χ),
    {i | uniform.inClass (Existential.embed hχ ∘ bitArgs M K (atMu i).val)} = B

theorem exact_iff : ExactAt B Unit ↔ FormulaAt B := by
  constructor
  · intro h χ hχ
    ext i
    change uniform.inClass _ ↔ i ∈ B
    rw [← Truth.formula_iff hχ i,← Eval.remove_rep,h]
    rfl
  · intro h i
    apply Value.ext
    intro p
    rw [Eval.remove_rep]
    exact (Truth.formula_iff (le_refl (ℵ_ 3)) i).trans
      (Set.ext_iff.mp (h _ le_rfl) i)

theorem begin_prescription (rules : Fact3) (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    #(A.SplitOrder B) ≤ ℵ_ 2 ∧ ShortClosed ℵ₁ (A.SplitOrder B) ∧
    PairKnaster (ℵ_ 2) (A.SplitOrder B) ∧ Uncollapsed (A.SplitOrder B) ∧
    Intermediate B (A.SplitOrder B) := by
  obtain ⟨size,cl,kn,_,low⟩ := first B ch
  have : Nonempty (A.SplitOrder B) := nonempty_of_closed aleph0_lt_aleph_one.le cl
  have reg : RegularHeight (ℵ_ 2) := by
    rw [← succ_mu]
    exact ⟨isRegular_succ aleph0_lt_aleph_one.le,aleph0_lt_aleph_one.trans (Order.lt_succ _)⟩
  refine ⟨size,cl,kn,?_,low,_,A.ArrayName.rich B ch⟩
  intro κ _
  rcases le_or_gt κ ℵ₁ with le|lt
  · exact rules.closed _ regular_mu _ cl _ le
  · exact rules.chain _ reg _ (cc_of_knaster reg.unct.le kn) _
      (succ_mu.ge.trans (Order.succ_le_iff.mpr lt))

theorem Intermediate.ch (s : Intermediate B Unit) : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ :=
  le_antisymm (enum_truth.mp s.1) (succ_aleph0.ge.trans (Order.succ_le_iff.mpr (cantor _)))

def number {P I : Type} [Preorder P] (N : I → Bool → TreeInput P) : Nodes.Pairs P I :=
  fun i b => (N i b).number

theorem prescribe (rules : Fact3) (s : Intermediate B Unit) :
    ∃ z : A.VertexSet B → Mu → Mu,
      #(OrderQ z) ≤ ℵ_ 2 ∧ PairKnaster ℵ₁ (OrderQ z) ∧
      Uncollapsed (OrderQ z) ∧ ExactAt B (OrderQ z) ∧
      ∀ (X I : Type) [LinearOrder I] [WellFoundedLT I]
        (N : I → Bool → TreeInput (Base z X))
        (choose : ∀ i : I, ∀ S : Rules (Nodes.numbered (number N)), Value (Stage S (Iio i))),
        ∃ D : Plan (Nodes.numbered (number N)),
          (∀ i, D.sideBefore i = choose i (prior D.terms (Iio i))) ∧
          (∀ i, ∃ F : Map (Nodes.Step D i) (D.Prefix (Iic i)),
            ∃ G : Map (D.Prefix (Iic i)) (Nodes.Step D i),
              Function.LeftInverse G F ∧ Function.RightInverse G F) ∧
          (D.initial.QuotientCC ℵ₁ → Uncollapsed D.Cond ∧ ExactAt B D.Cond) := by
  have ch := s.ch
  obtain ⟨_,x,h⟩ := s
  obtain ⟨size,kn,e,_⟩ := second h.law ch
  refine ⟨x.eval h.law,size,kn,ccc_all rules (ChainCondition.ccc_iff.mp
    (cc_of_knaster aleph0_lt_aleph_one.le kn)),fun i => (Eval.remove_rep ..).trans (e i),?_⟩
  intro X I _ _ N choose
  obtain ⟨D,g,k,w⟩ := arbitrary h.law ch (number N) choose
  exact ⟨D,g,k,fun cc => ⟨(w cc).2 rules,(w cc).1⟩⟩

end Continuum.Iteration.Prescribe
end
