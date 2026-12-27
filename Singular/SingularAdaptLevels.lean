import SingularAdaptLiteral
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

def δ := (mem_range_aleph_iff.mpr (infinite 2)).choose
def top := band δ

theorem anchor : aleph δ = width 2 := (mem_range_aleph_iff.mpr (infinite 2)).choose_spec
theorem room : width 2 < top := anchor.ge.trans_lt (baseLt δ)
theorem infTop : ℵ₀ ≤ top := (infinite 2).trans room.le

def outer : ℕ → Cardinal.{0}
  | 0 => width 0
  | 1 => width 1
  | n+2 => step δ n

def level : ℕ → Cardinal.{0}
  | 0 => ℵ₀
  | n+1 => Order.succ (outer n)

theorem outer_two : outer 2 = width 2 := (zeroStep δ).trans anchor

theorem largeOuter (n : ℕ) : ℵ₀ ≤ outer n := by
  match n with
  | 0 => exact le_rfl
  | 1 => exact infinite 1
  | _+2 => exact aleph0_le_aleph _

theorem stepBelow (n : ℕ) : level n ≤ outer n := by
  match n with
  | 0 => exact le_rfl
  | 1 => exact height_le 1
  | 2 => exact (height_le 2).trans_eq outer_two.symm
  | n+3 => exact (nextStep δ n).ge

theorem stepUp (n : ℕ) : outer n < level (n+1) := Order.lt_succ _
theorem up (n : ℕ) : level n < level (n+1) := (stepBelow n).trans_lt (stepUp n)
theorem monotone : StrictMono level := strictMono_nat_of_lt_succ up
theorem increasingOuter : StrictMono outer := strictMono_nat_of_lt_succ
  fun n => (stepUp n).trans_le (stepBelow _)

theorem low (n : Fin 3) : level n.val = height n.val := by
  fin_cases n <;> rfl

theorem smaller (n : ℕ) : outer n < top := by
  match n with
  | 0 => exact (infinite 2).trans_lt room
  | 1 => exact priorWidth.trans_lt room
  | n+2 => exact stepLt _ _

theorem short (n : ℕ) : level n < top := (stepBelow n).trans_lt (smaller n)

theorem cofinal {μ : Cardinal.{0}} (l : μ < top) : ∃ n, μ < level n := by
  obtain ⟨n,h⟩ := reaches l
  exact ⟨n+3,h.trans (stepUp (n+2))⟩

end Singular.Signal.Adapt
end
