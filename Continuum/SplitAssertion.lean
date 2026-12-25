import Continuum.ArrayRecovery
import Continuum.PowerLists
import Continuum.ExactFormula

/-! # The common set assertion between the two forcings of Theorem B -/

noncomputable section
namespace Continuum
open Cardinal Set SmallName SmallName.Internal Preparation
open BooleanTest.Game (pick_at)
open BooleanTest.Truth (join)

namespace A.ArrayName.Full

variable {B : Set Mu} {P : Type} [Preorder P] [Nonempty P]

theorem array_forced (cl : ShortClosed ℵ₁ P) (h : ∃ z : ArrayName B P, z.Rich) :
    assertion B P = ⊤ := by
  obtain ⟨z,h⟩ := h
  rw [assertion_eq]
  exact top_unique (le_iSup_of_le z (richSet_of h cl).ge)

theorem array_truth : assertion B Unit = ⊤ ↔ ∃ z : ArrayName B Unit, z.Rich := by
  constructor
  · intro h
    have a : (assertion B Unit).atCond () := by rw [h]; trivial
    rw [assertion_eq,join] at a
    exact a.imp fun _ => read_set
  · exact array_forced (fun _ _ _ => ⟨(),fun _ => le_rfl⟩)

end A.ArrayName.Full

namespace Iteration.Prescribe
open A.ArrayName.Full

variable {B : Set Mu} {P : Type} [Preorder P] [Nonempty P]

def afterA (B : Set Mu) (P : Type) [Preorder P] [Nonempty P] : Value P :=
  upperBound P ℵ₀ ℵ₁ ⊓ assertion B P

theorem afterA_iff : afterA B Unit = ⊤ ↔ Intermediate B Unit := by
  rw [afterA,inf_eq_top_iff,power_lists,array_truth]
  rfl

theorem afterA_forced (rules : Fact3) (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    #(A.SplitOrder B) ≤ ℵ_ 2 ∧ ShortClosed ℵ₁ (A.SplitOrder B) ∧
    PairKnaster (ℵ_ 2) (A.SplitOrder B) ∧ Uncollapsed (A.SplitOrder B) ∧
    ∃ _ : Nonempty (A.SplitOrder B), afterA B (A.SplitOrder B) = ⊤ := by
  obtain ⟨size,cl,kn,card,pow,g⟩ := begin_prescription rules B ch
  have ne := nonempty_of_closed aleph0_lt_aleph_one.le cl
  refine ⟨size,cl,kn,card,ne,?_⟩
  rw [afterA,power_lists.mpr pow,array_forced cl g,inf_top_eq]

end Iteration.Prescribe
end Continuum
end
