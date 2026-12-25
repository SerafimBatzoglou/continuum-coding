import Continuum.ProgramSize

/-! # Scheduling all subset names over the adjustments and computing the final tags -/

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
open Grove (Levels bits moveTree)
open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
variable {m : ℕ}

variable {k : ℕ}

open Iteration.Prescribe (compose_cc)

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt)
open Iteration.Blocks (Coord block digit slot past initial earlier)
open Bottom (Base head)
local notation "λ₁" => height (m+2)
local notation "K₁" => height (m+1)
variable {V : Type}

open Iteration.Blocks (Entries full)
open Iteration.Final (row)
variable [Nonempty P] {L : LabelsAt P V} {t : Rows m P}
    {T : Iteration.Trees (FinalBase m L) (Places m)} {D : Plan T}

omit [Nonempty P] in
theorem onto_plan (D : Plan T) : Function.Surjective (priorPlan D).proj :=
  fun p => ⟨D.start (⟨p,⊤⟩,⊤),rfl⟩

theorem plan_nonempty (D : Plan T) : Nonempty D.Cond :=
  ⟨D.start (⟨Classical.choice (inferInstance : Nonempty P),⊤⟩,⊤)⟩

omit [Nonempty P] in
theorem Scope.last (s : Scope P m 1) (cc : π.QuotientCC (height 1)) :
    Basis R m 0 := by
  have pool := s.pool 0 (Nat.zero_le _)
  refine ⟨Nat.zero_le _,?_,?_,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · intro j l
    exact lift_points (s.points j l)
      (pool.widen cc (height_reg j) (height_strict.monotone (by omega)))
  · intro j l
    exact pool.retain cc (increasing.monotone (Nat.zero_le _)) (s.collect j l)
  exact fun i l I sz => (s.collapsed i l I sz).map (Hits.transfer π)

theorem Applies.schedule (h : Applies t T) (s : Scope P m 1) (sz : #V ≤ width (m+2)) :
    ∃ D : Plan T, ∃ Y : Entries D, Schedule.Recorded D Y := by
  obtain ⟨S,a,d⟩ := base_dense s.density sz L
  have count := Schedule.count (width_mu m)
    ((height_le (m+1)).trans (increasing.monotone (Nat.le_succ _)))
    (power_width (Nat.lt_succ_self (m+1))) a (address_bound m)
  obtain ⟨H⟩ := s.collapsed (m+2) le_rfl _ count
  exact Schedule.schedule (infinite _) (height_reg (m+1)) (height_le (m+1)) (Order.lt_succ _)
    d T (H.transfer (head L _)) (fun D => (s.last (h D).1).collect (m+1) le_rfl)

theorem Applies.side (h : Applies t T) (s : Scope P m 1) (rule : Jech113aOver)
    {Y : Entries D} (rec : Schedule.Recorded D Y) (b : Index λ₁) (k : Option (Index K₁)) :
    D.sideValue (slot b k) = row (full Y b) (internalTag (full Y b)) k := by
  rw [rec.prefix_value]
  cases k with
  | some => rfl
  | none =>
    have := plan_nonempty D
    have cc := (s.pool 0 (Nat.zero_le _)).widen (h D).1 (height_reg m)
      (height_strict.monotone (by omega))
    exact prefix_tag rule (height_reg m) (s.points m (Nat.le_succ _)) (priorPlan D)
      (onto_plan D) cc (D.restrictTo (initial K₁ b))
      (compose (D.baseMap _) (head L _)) (fun _ => rfl) (Y b)

theorem Applies.branches (h : Applies t T) (s : Scope P m 1) (rule : Jech113aOver)
    {Y : Entries D} (rec : Schedule.Recorded D Y) (b : Index λ₁) (k : Option (Index K₁)) (x) :
    Grove.Exact ((t.move (priorPlan D)).B 0 (bottom m (b,k,x)))
      (lit (row (full Y b) (internalTag (full Y b)) k) x) := by
  rw [← h.side s rule rec b k]
  exact (h D).2 (slot b k) x

end Continuum.Preparation.Batch
end
