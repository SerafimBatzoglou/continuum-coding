import Continuum.OrdinalPreserved
import Continuum.InternalPlateau

/-! # Closed finite-aleph equalities in the current universe of each adjustment -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName.Internal
open Cardinal Value bSet Preparation Fol
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {κ μ : Cardinal.{0}} {m n : ℕ}

open FiniteHeight (base)

/-- Only the cardinals already reached by the adjustment are used. -/
def ThroughLevel (P : Type) [Preorder P] (n : ℕ) :=
  ∀ j < n, Preserved P (base (j+1))

theorem current (h : ThroughLevel P m) (v : Translate.Env P n) (x : Fin n) :
    evalF v (level m x) = get v x =ᴮ ground P (base m).ord := by
  apply level_of
  intro i l
  apply successor_preserved (aleph0_le_aleph _)
  exact (FiniteHeight.succ i).symm ▸ h i l

omit [Nonempty P] in
theorem through_of (h : Uncollapsed P) (n : ℕ) : ThroughLevel P n :=
  fun j _ => h _ (FiniteHeight.Tower.regular j).unct

theorem current_equal (h : ThroughLevel P (m+1)) :
    boolean_realize_sentence (_root_.V (Value P)) (powerEq m (m+1)) = ⊤ ↔
      Enumerates P (base m) (base (m+1)) := by
  have k : ThroughLevel P m := fun i l => h i (Nat.lt_succ_of_lt l)
  rw [powerEq_by m (m+1) (fun y => current k (DVec.cons y DVec.nil) 0)
    (fun y => current h (DVec.cons y (DVec.cons (ground P (base m).ord) DVec.nil)) 0)]
  have bound : base (m+1) ≤ 2 ^ base m := by
    rw [← FiniteHeight.succ]
    exact Order.succ_le_iff.mpr (cantor _)
  rw [lower_ground bound,inf_top_eq]
  exact power_lists

theorem adjust_equalities (rules : Fact3) (i : ℕ) (a : Lower i) :
    (∀ κ ≤ base (i+1), Preserved (Adjust (base i)) κ) ∧
    ∀ j < i+1, boolean_realize_sentence (_root_.V (Value (Adjust (base i))))
      (powerEq j (j+1)) = ⊤ := by
  obtain ⟨pr,lists,_⟩ := adjust_current rules i a
  refine ⟨pr,fun j l => ?_⟩
  exact (current_equal (fun k d => pr _ (FiniteHeight.mono (by omega)))).mpr (lists j l)

end Continuum.SmallName.Internal
end
