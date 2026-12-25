import Continuum.InactiveTrees

/-! # Transporting the tree axioms within a Boolean region -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation
open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Proper bits proper)
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {p q : P} {a : Value P} {Z W : FiniteHeight.Tower.Eval.Bits 1 P}

def EqualBits (p : P) (Z W : FiniteHeight.Tower.Eval.Bits 1 P) :=
  ∀ k x y, Same p (Z k x y) (W k x y)

namespace EqualBits

theorem rev (e : EqualBits p Z W) : EqualBits p W Z := fun k x y q l => (e k x y q l).symm

theorem below (e : EqualBits p Z W) (l : q ≤ p) : EqualBits q Z W :=
  fun k x y r d => e k x y r (d.trans l)

theorem someLevel (e : EqualBits p Z W) (f g : Label → Label)
    (h : (⨆ i, Z 2 (f i) (g i)).atCond p) : (⨆ i, W 2 (f i) (g i)).atCond p := by
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,d,i,h⟩ := (some_at ..).mp h q l
  exact ⟨r,d,i,(e _ _ _ _ (d.trans l)).mp h⟩

theorem someLink (e : EqualBits p Z W) (i : Label) (f g : Label → Label)
    (h : (⨆ x, Z 2 x i ⊓ Z 1 (f x) (g x)).atCond p) :
    (⨆ x, W 2 x i ⊓ W 1 (f x) (g x)).atCond p := by
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,d,x,a,b⟩ := (some_at ..).mp h q l
  exact ⟨r,d,x,(e _ _ _ _ (d.trans l)).mp a,(e _ _ _ _ (d.trans l)).mp b⟩

theorem transfer (e : EqualBits p Z W) (u : Proper Z p) : Proper W p := by
  constructor
  · intro q l x v
    rw [← e _ _ _ q l,u.unary q l]
    exact and_congr_right fun _ =>
      ⟨(e.below l).someLevel (fun _ => x) id,(e.rev.below l).someLevel (fun _ => x) id⟩
  · exact fun j => e.someLevel id (fun _ => j) (u.onto j)
  · exact fun q l j k x a b => u.disjoint q l j k x ((e _ _ _ q l).mpr a) ((e _ _ _ q l).mpr b)
  · intro q l x y h r d
    obtain ⟨s,k,i,j,a,b,t⟩ := u.typed q l x y ((e _ _ _ q l).mpr h) r d
    have sp := k.trans (d.trans l)
    exact ⟨s,k,i,j,(e _ _ _ s sp).mp a,(e _ _ _ s sp).mp b,t⟩
  · intro q l x y z a b
    exact (e _ _ _ q l).mp (u.trans q l x y z ((e _ _ _ q l).mpr a) ((e _ _ _ q l).mpr b))
  · intro q l j k y t a
    exact (e.below l).someLink j id (fun _ => y)
      (u.previous q l j k y t ((e _ _ _ q l).mpr a))
  · intro q l j x y z a b c d
    exact u.unique q l j x y z ((e _ _ _ q l).mpr a) ((e _ _ _ q l).mpr b)
      ((e _ _ _ q l).mpr c) ((e _ _ _ q l).mpr d)
  · intro q l x y z a b
    apply Or.imp_right _ (u.linear q l x y z ((e _ _ _ q l).mpr a) ((e _ _ _ q l).mpr b))
    intro h r d
    obtain ⟨s,k,t⟩ := h r d
    exact ⟨s,k,t.imp (e _ _ _ _ (k.trans (d.trans l))).mp (e _ _ _ _ (k.trans (d.trans l))).mp⟩

theorem number {i : Label} {f : ℕ → Label → Value P}
    (e : EqualBits p Z W) (u : BijectionAt Z i p f) : BijectionAt W i p f :=
  ⟨u.total,fun q l n x h => (e _ _ _ q l).mp (u.valid q l n x h),u.bij,
    fun q l x h => u.covers q l x ((e _ _ _ q l).mpr h)⟩
end EqualBits

end Continuum.Iteration.Prescribe
end
