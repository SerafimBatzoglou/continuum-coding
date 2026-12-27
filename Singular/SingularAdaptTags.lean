import SingularAdaptCalibrate
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open Singular.Wide.First (band bandSing bandCof baseLt step stepLt nextStep zeroStep reaches)
open StationaryName
open Diagram (O)
variable {n m : ℕ}

variable {a b d x y z : O}

def Initial (a : O) := a < Ordinal.omega0 ∨ (∃ n, a = (level n).ord) ∨ a = top.ord

def NextOf (x d : O) := Initial x ∧ Initial d ∧ x < d ∧
  ∀ z : O, Initial z → z < d → z ≤ x

theorem NextOf.unique (e : NextOf x d) (g : NextOf x a) : d = a := by
  rcases lt_trichotomy d a with l|l|l
  · exact (e.2.2.1.not_ge (g.2.2.2 _ e.2.1 l)).elim
  · exact l
  exact (g.2.2.1.not_ge (e.2.2.2 _ g.2.1 l)).elim

theorem Initial.correct (h : Initial x) : x = x.card.ord := by
  rcases h with h|⟨n,rfl⟩|rfl
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h
    simp
  · rw [card_ord]
  rw [card_ord]

theorem finInit (h : κ < ℵ₀) : Initial κ.ord :=
  .inl ((ord_lt_ord.mpr h).trans_eq ord_aleph0)

theorem stageInit (n : ℕ) : Initial (level n).ord := .inr (.inl ⟨n,rfl⟩)

theorem stageNext (n : ℕ) : NextOf (level n).ord (level (n+1)).ord := by
  refine ⟨stageInit n,stageInit _,ord_lt_ord.mpr (up _),?_⟩
  rintro z (h|⟨i,rfl⟩|rfl) t
  · exact h.le.trans (ord_aleph0.ge.trans (ord_le_ord.mpr (fits _)))
  · exact ord_le_ord.mpr (monotone.monotone
      (Nat.le_of_lt_succ (monotone.lt_iff_lt.mp (ord_lt_ord.mp t))))
  exact ((short _).not_ge (ord_lt_ord.mp t).le).elim

theorem finiteNext {c : Cardinal.{0}} (h : Order.succ c < ℵ₀) : NextOf c.ord (Order.succ c).ord := by
  have eq : Diagram.Next c.ord (Order.succ c).ord :=
    (Diagram.next_iff (by rw [card_ord])).mpr (by rw [card_ord])
  exact ⟨finInit ((Order.lt_succ _).trans h),finInit h,eq.2.2.1,
    fun _ z t => eq.2.2.2 _ z.correct t⟩

def Tagged (d : O) :=
  d = 0 ∨ d = (ℵ₀).ord ∨ d = top.ord ∨ ∃ x, NextOf x d

theorem levelTag (n : ℕ) : Tagged (level n).ord := by
  cases n with
  | zero => exact .inr (.inl rfl)
  | succ n => exact .inr (.inr (.inr ⟨_,stageNext n⟩))

theorem finiteTag (u : κ < ℵ₀) : Tagged κ.ord := by
  obtain ⟨n,rfl⟩ := lt_aleph0.mp u
  cases n with
  | zero => exact .inl (by simp)
  | succ n =>
    have e : (↑(n+1) : Cardinal.{0}) = Order.succ (n : Cardinal.{0}) := by
      rw [succ_eq_of_lt_aleph0 (natCast_lt_aleph0 (n := n)),Nat.cast_succ]
    rw [e] at u ⊢
    exact .inr (.inr (.inr ⟨_,finiteNext u⟩))

end Singular.Signal.Adapt
end
