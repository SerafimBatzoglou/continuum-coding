import Continuum.RegionInputs

/-! # Testing the quotient chain condition only over the active product -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation
open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Proper bits proper)
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {p q : P} {a : Value P} {Z W : FiniteHeight.Tower.Eval.Bits 1 P}

variable {R S : Type} [Preorder R] [Preorder S] {π : Projection R P}

theorem region_cc (ρ : Projection S (Region π a)) (h : ρ.QuotientCC ℵ₁) :
    (compose ρ (forgetRegion π a)).QuotientCC ℵ₁ := by
  intro r X active bad
  obtain ⟨s,k,w|w⟩ := Value.casesAt (pull π a) r
  · let y : Region π a := ⟨s,w⟩
    let F := forgetRegion π a
    obtain ⟨t,l,j,b⟩ := h y (fun i x => pull F (X i x)) (by
      intro q d i x u
      rw [← cone_region (ρ.proj x)]
      exact active _ ((show q.val ≤ s from d).trans k) i x u)
      (by
        intro q d i j ne x y u v z zx zy e
        rw [← cone_region (ρ.proj z)] at e
        exact bad q.val ((show q.val ≤ s from d).trans k) i j ne x y u v z zx zy e)
    refine ⟨t.val,(show t.val ≤ s from l).trans k,j,?_⟩
    intro q m i x b'
    exact b ⟨q,a.down (π.mono m) t.property⟩ m i x b'
  · obtain ⟨i⟩ := Index.nonempty aleph0_lt_aleph_one.le
    refine ⟨s,k,i,?_⟩
    intro q l j x u
    obtain ⟨t,y,z⟩ := active q (l.trans k) j x u q le_rfl
    exact (w t (y.trans l) (a.down (π.mono z) (ρ.proj x).property)).elim

variable {B : Set Mu} {X I : Type} [LinearOrder I] {T : Trees (WithCohen B X) I}

def activeProduct (D : Plan T) (b : Value (A.SplitOrder B)) :
    Projection (Selected D b) (Region (toA B X) b) where
  proj r := ⟨D.initial.proj r.val,r.property⟩
  mono _ _ d := D.initial.mono d
  lift r s d := by
    obtain ⟨t,l,h⟩ := (selectedTail D b).lift r s.val d
    exact ⟨t,l,h⟩

theorem selected_cc (D : Plan T) (b : Value (A.SplitOrder B))
    (h : (activeProduct D b).QuotientCC ℵ₁) : (selectedTail D b).QuotientCC ℵ₁ :=
  region_cc _ h

end Continuum.Iteration.Prescribe
end
