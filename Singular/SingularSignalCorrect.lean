import SingularSignalLayer
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Prescription
open Continuum Cardinal Value Set Preparation Preparation.Batch
open BooleanTest StationaryName Iteration.Prescribe
open Preparation.Batch.Arrays
local notation "height" => Continuum.Preparation.Batch.height
local notation "Ix" => Continuum.Index
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

open Iteration (Plan)
open Preparation.Bottom (Base)
variable [LinearOrder I] [WellFoundedLT I]
    {C : Batch.Rows m (Layer P)}
    {T : Iteration.Trees (Base (codes (array P) C) X) I}

theorem fixes (D : Plan T) :
    FixedHead (X := X) (Y := I) (L := codes (array P) C)
      (priorPlan D) (onAll D.levels) := by
  intro γ a
  apply (D.projection γ).determine
  intro p s g
  change ((D.projection γ).read _).atCond p ↔ _
  rw [(D.projection γ).test g]
  have eq : s.1 = p.val.base := g.1
  change (cone a).atCond (s.1.1.first) ↔ (cone a).atCond (p.val.base.1.first)
  rw [eq]

theorem correct (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (cl : ShortClosed ℵ₁ P) (k : PairKnaster (_root_.Order.succ ℵ₁) P)
    (D : Plan T) (cc : (priorPlan D).QuotientCC ℵ₁)
    (j : Ix (height 1)) (b : Bool) :
    BooleanTest.Eval.test D.Cond (Arrays.tag j b) =
      pull (priorPlan D) (lit (C.key j) b) := by
  refine le_antisymm ?_ (requested ch (array P) C
    (compose D.initial (Projection.left _ _)) j b)
  rw [← agreeTest ch]
  obtain ⟨u,v,h,a,e⟩ := enough ch cl k
  intro r g
  change (lit (C.key j) b).atCond ((priorPlan D).proj r)
  apply Value.regular
  intro p l
  by_contra! bad
  obtain ⟨y,t,z⟩ := (priorPlan D).lift _ _ l
  obtain ⟨s,d,x,w⟩ := Arrays.test_at.mp g y t
  have c : (priorPlan D).QuotientCC (height 1) :=
    (congrArg (priorPlan D).QuotientCC Arrays.first_card).mpr cc
  exact Arrays.AtFirst.exclude u v h e a c (fixes D) x s
    (fun _ o => bad _ (o.trans (((priorPlan D).mono d).trans z))) w

end Singular.Signal.Prescription
end
