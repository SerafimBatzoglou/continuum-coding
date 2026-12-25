import Continuum.TopTableChain

/-! # Arithmetic and exact table readings for the first two stages of descent -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}


open Set

open Fol TableOrder Grove
open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
variable {m : ℕ}
local notation "θ" => height m
local notation "ρ₀" => height (m+1)
local notation "μ₀" => height (m+2)
local notation "Trees" => Grove.Stage P θ ρ₀ I
local notation "π₀" => Grove.Stage.prior P θ ρ₀ I
variable {F : Books (height (m+1)) (height (m+2)) (Grove.Stage P (height m) (height (m+1)) I)}
    {D : Address (height (m+1)) (height (m+2)) → Value (Grove.Stage P (height m) (height (m+1)) I)}

variable [Nonempty (Grove.Stage P (height m) (height (m+1)) I)]

theorem Iterated.top_points (it : Iterated (m+2) P) (bij : ∀ b p, BijAt p (F b))
    (j : ℕ) (l : j ≤ m+1) : ClosurePoints (height (j+1)) (Sheet F D) := by
  rcases l.eq_or_lt with rfl|t
  · exact lift_points (it.points (m+1)) (it.tree_table_cc bij)
  exact (it.tree_settings bij).points (Order.succ_le_succ
    (increasing.monotone (Nat.le_of_lt_succ t))) (Grove.Stage.points it j t.le)

theorem Iterated.top_levels (it : Iterated (m+2) P) (bij : ∀ b p, BijAt p (F b)) :
    AdjustedLevels (Sheet F D) (m+1) :=
  it.retain (Nat.lt_succ_self _) (fun j l =>
    points_preserve (height_reg j) (it.top_points bij j l.le)) (it.tree_table_cc bij)

theorem Iterated.top_arithmetic [Nonempty (Sheet F D)] (it : Iterated (m+2) P)
    (sz : #I ≤ width (m+2)) (bij : ∀ b p, BijAt p (F b)) :
    boolean_realize_sentence (_root_.V (Value (Sheet F D))) (arithmeticTo (m+1)) = ⊤ := by
  apply (arithmetic_value _ _).mpr
  intro j l
  apply (it.top_levels bij).gch j (Nat.le_of_lt_succ l)
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
  · exact it.keep_power (Nat.lt_succ_self _) (it.tree_table_density sz) (it.tree_table_cc bij)
  have sm : height j < ρ₀ :=
    ((height_le j).trans (increasing.monotone (Nat.le_of_lt_succ lt))).trans_lt (Order.lt_succ _)
  exact (it.tree_settings bij).keep sm
    ((Grove.Stage.adjusted_fusion it (show m ≤ m+2 by omega)).keep sm (it.data.arithmetic j l))

theorem Iterated.top (it : Iterated (m+2) P) (cb : Jech32) (mc : Jech615)
    (sz : #I ≤ width (m+2)) (D : Address ρ₀ μ₀ → Value Trees) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R) (σ : Projection R Trees) (Z : Board ρ₀ R),
      Function.Surjective σ.proj ∧ DenseSize (width (m+2)) R ∧
      (compose σ π₀).QuotientCC μ₀ ∧ AdjustedLevels R (m+1) ∧
      (∀ j ≤ m+1, ClosurePoints (height (j+1)) R) ∧
      boolean_realize_sentence (_root_.V (Value R)) (arithmeticTo (m+1)) = ⊤ ∧
      Records Z (fun b => pull σ (D b)) ∧
      (∀ b x, readValue Z b x = lit (pull σ (D b)) x) ∧
      (∃ G : Ranked R Trees ρ₀, G.toProjection = σ ∧ G.Fuses (width m)) ∧
      (∀ (J : Type), #J < ρ₀ → ∀ (A : J → Value R) (r : R),
        ∃ s ≤ r, ∃ X : J → Value Trees, ∀ i, Same s (A i) (pull σ (X i))) := by
  obtain ⟨E,bij⟩ := (Grove.Stage.levels (I := I) it).enumerations cb le_rfl
  have s := it.tree_settings (F := E) bij
  have := Sheet.nonempty (E := E) (D := D) (height_reg m)
  exact ⟨Sheet E D,_,_,Sheet.prior E D,Sheet.written E D,Sheet.onto (height_reg _),
    it.tree_table_density sz,it.tree_table_cc bij,it.top_levels bij,it.top_points bij,
    it.top_arithmetic sz bij,Sheet.records mc s.reg s.cp bij,s.exact mc,
    ⟨Sheet.ranked E D,rfl,s.fuses⟩,fun _ => s.short⟩

end Continuum.Preparation.Batch
end
