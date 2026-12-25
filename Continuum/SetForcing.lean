import Continuum.SetClauses

/-! # Applying the Boolean set interpretation to the actual orders -/

noncomputable section
namespace Continuum
open Cardinal Set FiniteHeight Preparation

namespace Iteration.Prescribe
open BooleanTest

theorem full {B : Set Mu} (rules : Fact3) (s : Intermediate B Unit) :
    ∃ z : A.VertexSet B → Mu → Mu,
      #(OrderQ z) ≤ ℵ_ 2 ∧ PairKnaster ℵ₁ (OrderQ z) ∧
      Uncollapsed (OrderQ z) ∧
      (∀ j, Full.test (OrderQ z) j = Value.const _ (j ∈ B)) ∧
      ∀ (X I : Type) [LinearOrder I] [WellFoundedLT I]
        (N : I → Bool → TreeInput (Base z X))
        (choose : ∀ i : I, ∀ S : Rules (Nodes.numbered (number N)), Value (Iteration.Stage S (Iio i))),
        ∃ D : Plan (Nodes.numbered (number N)),
          (∀ i, D.sideBefore i = choose i (prior D.terms (Iio i))) ∧
          (∀ i, ∃ F : Map (Nodes.Step D i) (D.Prefix (Iic i)),
            ∃ G : Map (D.Prefix (Iic i)) (Nodes.Step D i),
              Function.LeftInverse G F ∧ Function.RightInverse G F) ∧
          (D.initial.QuotientCC ℵ₁ → Uncollapsed D.Cond ∧
            ∀ j, Full.test D.Cond j = Value.const _ (j ∈ B)) := by
  obtain ⟨z,sz,kn,card,bare,extend⟩ := prescribe rules s
  refine ⟨z,sz,kn,card,Full.prescribed bare,?_⟩
  intro X I _ _ N choose
  obtain ⟨D,side,iso,h⟩ := extend X I N choose
  exact ⟨D,side,iso,fun cc => ⟨(h cc).1,Full.prescribed (h cc).2⟩⟩

end Iteration.Prescribe

theorem Limits.single_in_model (rules : Fact3) {z : Kappa → Mu → Mu}
    (inj : Function.Injective z) (small : Limits.Few z) (i : Mu) :
    #(Q (Limits.single z i)) ≤ ℵ_ 2 ∧ Limits.Knaster (Q (Limits.single z i)) ∧
      Uncollapsed (Q (Limits.single z i)) ∧
      BooleanTest.Full.test (Q (Limits.single z i)) i = ⊤ := by
  obtain ⟨sz,k,t⟩ := Limits.force_single inj small i
  exact ⟨sz,k,ccc_all rules k.ccc,(BooleanTest.Full.test_eq ..).trans t⟩

theorem Preparation.set_output (rules : Fact3) (club : StationaryName.Jech113a)
    {m : ℕ} (height : 2 ≤ m+1) (h : Split m Unit) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), CCC P ∧ Uncollapsed P ∧
      Tower.Full.assertions P m = ⊤ ∧ Obstruction P ∧
      (Large.Inamdar23 → Large.Inamdar29 →
        ∀ δ, Large.Supercompact δ → base (m+1) < δ ∧ Large.Survives δ P) := by
  obtain ⟨a,D,r,F,x,hx⟩ := h
  let S := r.read le_rfl
  have f : LevelTree.FamilyAt ℵ₀ D.first := by simpa only [base0] using F.read (Tower.regular 0)
  obtain ⟨_,D,cc,_,z,k,s⟩ := S.final_order height club a.read.ch a.read.high
    f.independent f.normal hx.law
  exact ⟨D.Cond,_,inferInstance,cc,ccc_all rules cc,Tower.Full.force z,
    Limits.forced_obstruction a.read.ch cc (Limits.requested_proper S.key) k,s⟩

end Continuum
end
