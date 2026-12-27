import SingularAdaptLevels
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

theorem fits (i : ℕ) : ℵ₀ ≤ level i := monotone.monotone (Nat.zero_le i)

theorem identityHits (P : Type) [Preorder P] (h : #I ≤ κ) : Nonempty (Hits P κ I) := by
  obtain ⟨e⟩ : Nonempty (I ↪ Ix κ) := (le_def _ _).mp (h.trans_eq (mk_ord_toType κ).symm)
  exact ⟨⟨fun j i => Value.const P (j = e i),fun _ _ _ _ a b =>
    e.injective (Eq.trans (Eq.symm a) b),fun i p => ⟨p,le_rfl,e i,rfl⟩⟩⟩

theorem Bounds.targets (h : Bounds top P) (n : ℕ) (j : #I ≤ outer n) :
    Nonempty (Hits P (level n) I) := by
  match n with
  | 0 => exact identityHits P j
  | 1 => exact h.low.collapsed 1 (by decide) _ j
  | 2 => exact h.low.collapsed 2 (by decide) _ (j.trans_eq outer_two)
  | n+3 => exact identityHits P (j.trans (nextStep δ n).le)

theorem Bounds.preserve (h : Bounds top P) (n : ℕ) : Preserved P (level (n+1)) := by
  match n with
  | 0 => exact h.low.levels.preserved 0 (by decide)
  | 1 => exact h.low.levels.preserved 1 le_rfl
  | n+2 =>
    have l := largeOuter (n+2)
    exact points_preserve ⟨isRegular_succ l,l.trans_lt (Order.lt_succ _)⟩
      (h.points _ (outer_two.ge.trans (increasingOuter.monotone (by omega))) (smaller _).le)

theorem Bounds.succTop (h : Bounds top P) : Preserved P (Order.succ top) :=
  points_preserve ⟨isRegular_succ infTop,infTop.trans_lt (Order.lt_succ _)⟩
    (h.points _ room.le le_rfl)

open SmallName Internal
variable [Nonempty P]

theorem fromHits (d : κ < Order.succ τ) (i : ℵ₀ ≤ τ)
    (h : Preserved P (Order.succ τ))
    (u : ∀ I : Type, #I ≤ τ → Nonempty (Hits P κ I)) (x : Obj P) :
    ordinalValue x ⊓ SmallName.Internal.small x (ground P κ.ord) =
      x ∈ᴮ ground P (Order.succ τ).ord := by
  apply successor_from_covers d h
  intro a lt p
  have bound : #(Order.succ a).ToType ≤ τ := by
    rw [mk_toType,Ordinal.card_le_iff]
    exact (isSuccLimit_ord (i.trans (Order.le_succ _))).succ_lt lt
  obtain ⟨k⟩ := u _ bound
  exact k.cover _ p

theorem Bounds.inside (h : Bounds top P) (n : ℕ) (x : Obj P) :
    ordinalValue x ⊓ SmallName.Internal.small x (ground P (level n).ord) =
      x ∈ᴮ ground P (level (n+1)).ord :=
  fromHits (τ := outer n) (up n) (largeOuter n) (h.preserve n) (fun _ => h.targets n) x

omit [Nonempty P] in
theorem Bounds.cap (h : Bounds top P) : CollectsAt top P := h.collect _ room.le le_rfl

theorem Bounds.ordinal (h : Bounds top P) {x : Obj P} (a : Packed top x)
    (m : (ordinalValue x).atCond p) :
    (x ∈ᴮ ground P (Order.succ top).ord).atCond p := by
  rw [← fromHits (Order.lt_succ top) infTop h.succTop (fun _ => identityHits P) x,
    adjusted_size infTop le_rfl h.cap (fun _ => identityHits P)]
  exact ⟨m,a.in_domain_at infTop h.cap le_rfl p⟩

end Singular.Signal.Adapt
end
