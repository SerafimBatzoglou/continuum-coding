module

public import Continuum.ProjectedLow

/-! # A bound uniform for all extensions with a projection and predense rows -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

open Exclusion Cardinal Tags
variable {j : Mu} {X Y : Type} {tag : V → Mu} {z : V → Mu → Mu}

theorem projected_block (groups : Supplies j tag z) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inj : Function.Injective z) (x : Kappa → Real (Level (Labels.label tag z) X Y)) :
    ∃ β : Mu, Labels.zero < β ∧
      ∀ (R : Type) [Preorder R] (π : Projection R (Level (Labels.label tag z) X Y)),
        Thins ℵ₁ R → ∀ (color : Kappa → Mu → Value R) (p : R),
        (∀ a, (⨆ v, color a v).atCond p) →
        ∃ r ≤ p, CopyAt (Presentation.K (rep j)) (edges (liftReal π ∘ x) β) color r := by
  obtain ⟨J,f,β,b,pos,rows⟩ := thinned_rows groups ch inj x
  refine ⟨β,pos,?_⟩
  intro R _ π thin c p full
  choose q qp v dec using fun a => (some_at ..).mp (full a) p le_rfl
  let d := fun a => (v a,Labels.zero)
  obtain ⟨s⟩ := schedule b thin rows (d ∘ f) (q ∘ f)
  let L : Triples Kappa := fun a b w => ∀ t, (edges (liftReal π ∘ x) β a b w).atCond t
  let u : Schedule j L d q := ⟨s.Y.trans f,s.base,s.value,s.same,s.below,s.predense,
    fun a b w e i k l t => projected_low (x := x ∘ f) (s.cross a b w e i k l) π t⟩
  let a := u.Y (Hub.c,0)
  exact ⟨q a,qp a,row_copy u (u.below _ _) dec (fun _ _ _ h => h)⟩

theorem blocked_after (groups : Supplies j tag z) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inj : Function.Injective z) (x : Kappa → Real (Level (Labels.label tag z) X Y))
    (π : Projection P (Level (Labels.label tag z) X Y)) (thin : Thins ℵ₁ P) :
    Blocked j (liftReal π ∘ x) := by
  obtain ⟨β,pos,b⟩ := projected_block groups ch inj x
  exact ⟨β,pos,b P π thin⟩

end Continuum.BooleanTest
end
