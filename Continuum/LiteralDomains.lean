import Continuum.LiteralTest
import Continuum.ExactFormula
import Continuum.AdjustedLiterals

/-! # Definition E at the original and the adjusted second cardinal -/

noncomputable section
namespace Continuum
open Cardinal Value Language SmallName BooleanTest
variable {P : Type} [Preorder P]

namespace Iteration.Prescribe
open SmallName.Compiled

theorem exact_literal (B : Set Mu) (P : Type) [Preorder P] :
    ExactAt B P ↔ ∀ i, literalTest P Kappa i = Value.const P (i ∈ B) := by
  simp only [ExactAt,literal_eq]

theorem literal_domains [Nonempty P] (cap : Collects (ℵ_ 2) P) (i : Mu) :
    existsIn (args P i) TestFormula.uniform (fun _ => ⊤) = literalTest P Kappa i ∧
    ∀ χ : Cardinal.{0}, ℵ_ 3 ≤ χ →
      existsIn (args P i) TestFormula.uniform (hereditary χ) = literalTest P Kappa i := by
  rw [literal_eq]
  exact ⟨test_in_V_of_bound cap i,fun _ h => test_eq_of_bound cap h i⟩

end Iteration.Prescribe

namespace Preparation.Batch.Arrays

theorem literal_adjusted (P : Type) [Preorder P] (i : Mu) :
    literalTest P Domain i = test P i := by
  rw [← Arrays.Eval.ordinal_eq]
  unfold literalTest Arrays.Eval.ordinalTest
  exact iSup_congr fun x => iSup_congr fun t => iSup_congr fun g =>
    congrArg (fun y => BooleanTest.Eval.orderName i t g ⊓ y) (all_thresholds t x)

open Adjusted.Compiled (args)

theorem literal_domains [Nonempty P] {m : ℕ} (s : Basis P m 0) (h : 1 ≤ m) (i : Mu) :
    cert (width (m+1)) (args P i) TestFormula.uniform = literalTest P Domain i ∧
    ∀ D : Obj P → Value P, (∀ x, Packed (width 2) x → D x = ⊤) →
      existsIn (args P i) TestFormula.uniform D = literalTest P Domain i := by
  rw [literal_adjusted]
  exact ⟨at_level s h i,in_domain s h i⟩

end Preparation.Batch.Arrays
end Continuum
end
