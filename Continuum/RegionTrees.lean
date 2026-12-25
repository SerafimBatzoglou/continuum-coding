import Continuum.TreeAgreement

/-! # Pair names need satisfy the tree axioms only where they are used -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation
open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Proper bits proper)
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {p q : P} {a : Value P} {Z W : FiniteHeight.Tower.Eval.Bits 1 P}

open FiniteHeight.Tower.Full (valid_iff)

structure TreeOn (a : Value P) where
  Z : FiniteHeight.Tower.Eval.Bits 1 P
  proper : ∀ p, a.atCond p → Proper Z p
  above : ∀ p, a.atCond p → ∀ i j x, i < j → (Z 2 x i).atCond p →
    (⨆ y, Z 2 y j ⊓ Z 1 x y).atCond p
  count : ∀ i, height firstLevel ≤ i → ∀ p, a.atCond p → ∃ q ≤ p, ∃ e, BijectionAt Z i q e

namespace TreeOn
variable (N : TreeOn a)

def extend : FiniteHeight.Tower.Eval.Bits 1 P :=
  fun k x y => (a ⊓ N.Z k x y) ⊔ (aᶜ ⊓ (Spare.spare P).Z k x y)

theorem active (h : a.atCond p) : EqualBits p N.Z N.extend := by
  intro k x y q l
  refine ⟨fun d => left_at ⟨a.down l h,d⟩,fun b => ?_⟩
  apply Value.regular
  intro r d
  obtain ⟨s,t,u|u⟩ := b r d
  · exact ⟨s,t,u.2⟩
  · exact (u.1 s le_rfl (a.down (t.trans (d.trans l)) h)).elim

theorem inactive (h : aᶜ.atCond p) : EqualBits p (Spare.spare P).Z N.extend := by
  intro k x y q l
  refine ⟨fun d => right_at ⟨Value.down _ l h,d⟩,fun b => ?_⟩
  apply Value.regular
  intro r d
  obtain ⟨s,t,u|u⟩ := b r d
  · exact (h s (t.trans (d.trans l)) u.1).elim
  · exact ⟨s,t,u.2⟩

def input : TreeInput P where
  Z := N.extend
  proper p := by
    apply (valid_iff _).mp
    apply Value.regular
    intro q _
    obtain ⟨r,d,h|h⟩ := Value.casesAt a q
    · exact ⟨r,d,(valid_iff _).mpr ((N.active h).transfer (N.proper r h))⟩
    · exact ⟨r,d,(valid_iff _).mpr ((N.inactive h).transfer ((Spare.spare P).proper r))⟩
  above p i j x t b := by
    apply Value.regular
    intro q l
    obtain ⟨r,d,h|h⟩ := Value.casesAt a q
    · have e := N.active h
      exact ⟨r,d,e.someLink j (fun _ => x) id
        (N.above r h i j x t ((e _ _ _ r le_rfl).mpr (Value.down _ (d.trans l) b)))⟩
    · have e := N.inactive h
      exact ⟨r,d,e.someLink j (fun _ => x) id
        ((Spare.spare P).above r i j x t ((e _ _ _ r le_rfl).mpr (Value.down _ (d.trans l) b)))⟩
  count i l p := by
    obtain ⟨r,d,h|h⟩ := Value.casesAt a p
    · obtain ⟨q,k,e,w⟩ := N.count i l r h
      exact ⟨q,k.trans d,e,((N.active h).below k).number w⟩
    · obtain ⟨q,k,e,w⟩ := (Spare.spare P).count i l r
      exact ⟨q,k.trans d,e,((N.inactive h).below k).number w⟩
end TreeOn

end Continuum.Iteration.Prescribe
end
