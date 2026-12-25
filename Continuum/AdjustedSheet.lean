import Continuum.SheetCollection
import Continuum.SheetChain
import Continuum.AdjustedCut

/-! # Forcing arbitrary tables on the full interval computed by the adjustments -/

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

open Fol TableOrder
open FiniteHeight.Values (Jech32 Jech615)
variable [Nonempty P] {m : ℕ} {F : Books (height (m+1)) (height (m+2)) P}
    {D : Address (height (m+1)) (height (m+2)) → Value P}

omit [Nonempty P] in
theorem Iterated.settings (it : Iterated n P) (bij : ∀ b p, BijAt p (F b)) :
    Sheet.Settings F (width m) :=
  ⟨infinite m,rfl,it.points m,it.collect m,bij⟩

theorem Iterated.table_points (it : Iterated (m+2) P) (bij : ∀ b p, BijAt p (F b))
    (j : ℕ) (l : j ≤ m+1) : ClosurePoints (height (j+1)) (Sheet F D) := by
  rcases l.eq_or_lt with rfl|lt
  · exact Sheet.upper_points it (by omega) bij
  · exact (it.settings bij).points (Order.succ_le_succ (increasing.monotone
      (Nat.le_of_lt_succ lt))) (it.points j)

theorem Iterated.table_levels (it : Iterated (m+2) P) (bij : ∀ b p, BijAt p (F b)) :
    AdjustedLevels (Sheet F D) (m+1) :=
  it.retain (Nat.lt_succ_self _) (fun j l =>
    points_preserve (height_reg j) (it.table_points bij j l.le))
    (Sheet.quotient it (by omega) bij)

theorem Iterated.table_arithmetic [Nonempty (Sheet F D)] (it : Iterated (m+2) P)
    (bij : ∀ b p, BijAt p (F b)) :
    boolean_realize_sentence (_root_.V (Value (Sheet F D))) (arithmeticTo (m+1)) = ⊤ := by
  apply (arithmetic_value _ _).mpr
  intro j l
  apply (it.table_levels bij).gch j (Nat.le_of_lt_succ l)
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
  · exact Sheet.upper_power it bij
  exact (it.settings bij).keep
    (((height_le j).trans (increasing.monotone (Nat.le_of_lt_succ lt))).trans_lt
      (Order.lt_succ _)) (it.data.arithmetic j l)

theorem Iterated.table (it : Iterated (m+2) P) (cb : Jech32) (mc : Jech615)
    (D : Address (height (m+1)) (height (m+2)) → Value P) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R) (π : Projection R P) (Z : Board (height (m+1)) R),
      Function.Surjective π.proj ∧ DenseSize (width (m+2)) R ∧
      π.QuotientCC (height (m+2)) ∧ AdjustedLevels R (m+1) ∧
      (∀ j ≤ m+1, ClosurePoints (height (j+1)) R) ∧
      boolean_realize_sentence (_root_.V (Value R)) (arithmeticTo (m+1)) = ⊤ ∧
      Records Z (fun b => pull π (D b)) ∧
      (∀ b x, readValue Z b x = lit (pull π (D b)) x) ∧
      (∀ (I : Type), #I < height (m+1) → ∀ (A : I → Value R) (r : R),
        ∃ s ≤ r, ∃ B : I → Value P, ∀ i, Same s (A i) (pull π (B i))) := by
  obtain ⟨E,bij⟩ := it.data.levels.enumerations cb (Nat.le_succ (m+1))
  have s := it.settings (F := E) bij
  have := Sheet.nonempty (E := E) (D := D) (height_reg m)
  exact ⟨Sheet E D,_,_,Sheet.prior E D,Sheet.written E D,Sheet.onto (height_reg _),
    Sheet.upper_density it,Sheet.quotient it (by omega) bij,it.table_levels bij,it.table_points bij,
    it.table_arithmetic bij,Sheet.records mc s.reg s.cp bij,s.exact mc,fun _ => s.short⟩

end Continuum.Preparation.Batch
end
