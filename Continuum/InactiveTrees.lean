import Continuum.PrescriptionSets

/-! # Filling unused parts of a pair name when the first generic fixes another length -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation
open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Proper bits proper)
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {p q : P} {a : Value P} {Z W : FiniteHeight.Tower.Eval.Bits 1 P}

namespace Spare

/-- An auxiliary order used only off the chosen Boolean region. -/
theorem coding : Nonempty (Label ≃ Label × ℕ) := by
  apply Cardinal.eq.mp
  rw [mk_prod,lift_id,lift_id,Cardinal.mk_nat,mk_ord_toType]
  have k := FiniteHeight.Tower.inf 1
  exact le_antisymm (le_mul_of_one_le_right' (one_le_aleph0))
    ((mul_le_mul' le_rfl k).trans_eq (mul_eq_self k))

def split : Label ≃ Label × ℕ := Classical.choice coding

def auxiliary : LevelTree (base 1) where
  level i := {x | (split x).1 = i}
  pred x y := (split x).1 < (split y).1 ∧ (split x).2 = (split y).2
  onto i := ⟨split.symm (i,0),by simp⟩
  disjoint h k := Eq.trans (Eq.symm h) k
  typed {u v} h := ⟨_,_,rfl,rfl,h.1⟩
  trans a b := ⟨lt_trans a.1 b.1,a.2.trans b.2⟩
  previous {i j y} l h := by
    change (split y).1 = j at h
    refine ⟨split.symm (i,(split y).2),?_,?_⟩
    · simp [h,l]
    · intro z a
      apply split.injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext a.1 a.2.2
  linear {u v w} a b := by
    have eq := a.2.trans b.2.symm
    rcases lt_trichotomy (split u).1 (split v).1 with l|l|l
    · exact .inl ⟨l,eq⟩
    · exact .inr (.inl (split.injective (Prod.ext l eq)))
    · exact .inr (.inr ⟨l,eq.symm⟩)

theorem atLevel (x i : Label) (p : P) :
    (bits auxiliary 2 x i).atCond p ↔ (split x).1 = i := auxiliary.bit_two x i

theorem ordered (x y : Label) (p : P) :
    (bits auxiliary 1 x y).atCond p ↔ (split x).1 < (split y).1 ∧ (split x).2 = (split y).2 :=
  auxiliary.bit_one x y

def spare (P : Type) [Preorder P] : TreeInput P where
  Z := bits auxiliary
  proper := proper _
  above p i j x lt h := by
    have eq := (atLevel x i p).mp h
    refine pick_at (split.symm (j,(split x).2)) ⟨(atLevel ..).mpr ?_,(ordered ..).mpr ?_⟩
    · simp
    · simp [eq,lt]
  count i _ p := by
    let f := fun (n : ℕ) (x : Label) => Value.const P (split x = (i,n))
    refine ⟨p,le_rfl,f,fun n => pick_at (split.symm (i,n)) (split.apply_symm_apply _),?_,?_,?_⟩
    · exact fun q _ n x e => (atLevel ..).mpr (congrArg Prod.fst e)
    · intro q _ n m x y e g
      rw [← split.injective.eq_iff,show split x = (i,n) from e,show split y = (i,m) from g]
      simp
    · intro q _ x h
      exact pick_at (split x).2 (Prod.ext ((atLevel ..).mp h) rfl)
end Spare

end Continuum.Iteration.Prescribe
end
