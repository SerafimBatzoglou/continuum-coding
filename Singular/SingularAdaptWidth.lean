import SingularAdaptTags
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

abbrev limit := Order.succ top
abbrev Token := Ix limit
abbrev Ground := Origin top

theorem sourceBounds : Bounds top Ground :=
  (Bounds.base room.le).pass (sourceClosed (priorWidth.trans room.le))
    ((lowSplit (priorWidth.trans room.le)).quotient sourceThin)

structure Width (a : O) (κ : Cardinal.{0}) : Prop where
  small : κ.ord ≤ a
  tag : Tagged κ.ord
  hits : ∀ I : Type, #I ≤ a.card → Nonempty (Hits Ground κ I)

theorem findWidth (h : a < limit.ord) : ∃ κ, Width a κ := by
  have le : a.card ≤ top := Order.lt_succ_iff.mp (lt_ord.mp h)
  rcases le.eq_or_lt with e|l
  · exact ⟨_,Cardinal.ord_card_le a,.inr (.inr (.inl (congrArg Cardinal.ord e))),
      fun _ => identityHits _⟩
  rcases lt_or_ge a.card ℵ₀ with v|v
  · exact ⟨_,Cardinal.ord_card_le a,finiteTag v,fun _ => identityHits _⟩
  have step (n : ℕ) (d : a.card < level n) : ∃ κ, Width a κ := by
    induction n with
    | zero => exact (v.not_gt d).elim
    | succ n ih =>
      rcases lt_or_ge a.card (level n) with t|t
      · exact ih t
      refine ⟨level n,(ord_le_ord.mpr t).trans (Cardinal.ord_card_le a),levelTag n,?_⟩
      exact fun _ z => sourceBounds.targets n (z.trans (Order.lt_succ_iff.mp d))
  obtain ⟨n,t⟩ := cofinal l
  exact step n t

def size (a : O) : Cardinal.{0} := if h : a < limit.ord then (findWidth h).choose else 0

def widthAt (a : O) := (size a).ord

theorem valid (h : a < limit.ord) : Width a (size a) := by
  rw [size,dite_eq_left h]
  exact (findWidth h).choose_spec

theorem shortWidth (h : a < limit.ord) : widthAt a ≤ top.ord := by
  apply ord_le_ord.mpr
  exact Order.lt_succ_iff.mp (ord_lt_ord.mp ((valid h).small.trans_lt h))

end Singular.Signal.Adapt
end
