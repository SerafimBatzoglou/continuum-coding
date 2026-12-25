import Continuum.SheetSize
import Continuum.RelativeThinning
import Continuum.AdjustedChain

/-! # The chain condition, upper height and top power for tables after the adjustments -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


namespace Sheet
variable {a c : Sheet E D}


open scoped Classical
variable {τ ν : Cardinal.{0}} {I J : Type}

variable {B : Catalog P κ τ} {inf : ℵ₀ ≤ τ} {succ : κ = Order.succ τ}

theorem thin_dense (all : Complete B) (inf : ℵ₀ ≤ τ) (succ : κ = Order.succ τ)
    (le : κ ≤ ν) (pow : ν ^ τ ≤ ν) (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b)) : ThinDense (prior E D) (Order.succ ν) := by
  refine ⟨{a | ∃ k, Saved B inf succ a k},fun a => ?_,?_⟩
  · obtain ⟨c,l,u⟩ := save all inf succ a
    exact ⟨c,u,l⟩
  intro I f g big
  obtain ⟨T,t,eq⟩ := thin (f := f) g pow le (Order.succ_le_iff.mp big)
  exact ⟨T,Order.succ_le_iff.mpr t,fun i m j n => join reg cp bij (eq i m j n)⟩

variable {m n : ℕ} {F : Books (Batch.height (m+1)) (Batch.height (m+2)) P}
    {V : Address (Batch.height (m+1)) (Batch.height (m+2)) → Value P}

theorem quotient (it : Iterated n P) (lt : m < n)
    (bij : ∀ b p, BijAt p (F b)) : (prior F V).QuotientCC (Batch.height (m+2)) := by
  have sz : #(Index (width m)) < Batch.height (m+1) :=
    (mk_ord_toType _).trans_lt (Order.lt_succ _)
  obtain ⟨B,all⟩ := it.data.matrices lt sz sz
  have pow : width (m+1) ^ width m = width (m+1) := by
    rw [width,← power_mul,mul_eq_self (infinite _)]
  exact ThinDense.quotient it (j := m+1)
    (thin_dense (B := B) all (infinite m) rfl (height_le (m+1)) pow.le
      (height_reg m) (it.points m) bij)

theorem upper_points (it : Iterated n P) (lt : m < n) (bij : ∀ b p, BijAt p (F b)) :
    ClosurePoints (Batch.height (m+2)) (Sheet F V) :=
  lift_points (it.points (m+1)) (quotient it lt bij)

theorem upper_density (it : Iterated (m+2) P) :
    DenseSize (width (m+2)) (Sheet F V) := by
  have sz : #(Index (width m)) < Batch.height (m+1) :=
    (mk_ord_toType _).trans_lt (Order.lt_succ _)
  obtain ⟨B,all⟩ := it.data.matrices (show m < m+2 by omega) sz sz
  have pow : width (m+2) ^ width m = width (m+2) := by
    have inf := infinite m
    rw [width,← power_mul,mul_eq_left (infinite (m+1)) (increasing.monotone (by omega))
      (aleph0_pos.trans_le inf).ne']
  exact density (B := B) all (infinite m) rfl
    ((height_le (m+1)).trans (increasing.monotone (by omega))) (height_le (m+2)) pow
    (DenseSize.of_size it.data.small)

theorem upper_power (it : Iterated (m+2) P) (bij : ∀ b p, BijAt p (F b)) :
    Enumerates (Sheet F V) (Batch.height (m+1)) (Batch.height (m+2)) :=
  it.keep_power (Nat.lt_succ_self _) (upper_density it) (quotient it (by omega) bij)

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
