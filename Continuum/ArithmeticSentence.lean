import Continuum.LocalWellOrder

/-! # The same closed arithmetic sentence before and after the finite adjustment -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation
open Cardinal Value SmallName SmallName.Internal bSet Fol
open FiniteHeight (base)
open FiniteHeight.Template.Boolean
open FiniteHeight.Values (Jech615 Jech32)

variable {P : Type} [Preorder P] [Nonempty P] {δ ζ : Cardinal.{0}} {n m : ℕ}


/-- The n+1 successive power set equalities, with no ordinal parameters. -/
def arithmeticTo : ℕ → sentence L_ZFC
  | 0 => powerEq 0 1
  | j+1 => bd_and (arithmeticTo j) (powerEq (j+1) (j+2))

theorem arithmetic_value (P : Type) [Preorder P] [Nonempty P] (n : ℕ) :
    boolean_realize_sentence (_root_.V (Value P)) (arithmeticTo n) = ⊤ ↔
      ∀ j < n+1, boolean_realize_sentence (_root_.V (Value P)) (powerEq j (j+1)) = ⊤ := by
  induction n with
  | zero =>
    rw [arithmeticTo]
    exact ⟨fun h j l => (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)).symm ▸ h,
      fun h => h 0 (by decide)⟩
  | succ n ih =>
    have e : boolean_realize_sentence (_root_.V (Value P)) (arithmeticTo (n+1)) =
        boolean_realize_sentence (_root_.V (Value P)) (arithmeticTo n) ⊓
          boolean_realize_sentence (_root_.V (Value P)) (powerEq (n+1) (n+2)) := by
      rw [arithmeticTo,boolean_realize_sentence,boolean_realize_bounded_formula_and]
    rw [e,inf_eq_top_iff,ih]
    refine ⟨fun h j l => ?_,fun h =>
      ⟨fun j l => h j (Nat.lt_succ_of_lt l),h _ (Nat.lt_succ_self _)⟩⟩
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · exact h.2
    · exact h.1 j lt

theorem arithmetic_ground (n : ℕ) :
    boolean_realize_sentence (_root_.V (Value Unit)) (arithmeticTo n) = ⊤ ↔ Lower (n+1) := by
  rw [arithmetic_value]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  have c : CCC Unit := fun _ _ => Set.to_countable _
  have k : base (j+1) ≤ 2 ^ base j := by
    rw [← FiniteHeight.succ]
    exact Order.succ_le_iff.mpr (cantor _)
  rw [powerEq_value c,lower_ground k,inf_top_eq,← successor_truth]
  exact power_lists

theorem Batch.StageData.adjusted (s : Batch.StageData P (n+1)) :
    boolean_realize_sentence (_root_.V (Value P)) (arithmeticTo n) = ⊤ :=
  (arithmetic_value P n).mpr s.gch

end Continuum.Preparation
end
