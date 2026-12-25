import Continuum.AdjustedCut

/-! # Bijections on the full order from local Boolean graphs -/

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
variable {a : I} {b : J}


structure BijAt (p : P) (e : I → J → Value P) : Prop where
  total : ∀ i, (⨆ j, e i j).atCond p
  onto : ∀ j, (⨆ i, e i j).atCond p
  exactEq : ∀ q ≤ p, ∀ i k j l, (e i j).atCond q → (e k l).atCond q → (i = k ↔ j = l)

theorem BijAt.lift {e : I → J → Value P} (π : Projection R P) (h : BijAt (π.proj r) e) :
    BijAt r (fun i j => pull π (e i j)) := by
  refine ⟨?_,?_,fun _ l => h.exactEq _ (π.mono l)⟩
  · intro i
    rw [← pull_join]
    exact h.total i
  · intro j
    rw [← pull_join]
    exact h.onto j

theorem choose_bijection (loc : ∀ p : P, ∃ q ≤ p, ∃ e : I → J → Value P, BijAt q e) :
    ∃ e : I → J → Value P, ∀ p, BijAt p e := by
  let D := {q : P | ∃ e : I → J → Value P, BijAt q e}
  obtain ⟨T,sub,anti,pred⟩ := antichain D
  choose g ok using fun t : T => sub t.property
  let e (i : I) (j : J) := ⨆ t : T, cone t.val ⊓ g t i j
  have many (p : P) : ∃ q ≤ p, ∃ t : T, q ≤ t.val := by
    obtain ⟨s,l,m⟩ := loc p
    obtain ⟨t,b,u,d,k⟩ := pred s m
    exact ⟨u,d.trans l,⟨t,b⟩,k⟩
  have use (t : T) (i j) (p) (l : p ≤ t.val) (m : (g t i j).atCond p) :
      (e i j).atCond p := pick_at t ⟨fun _ d => ⟨_,le_rfl,d.trans l⟩,m⟩
  refine ⟨e,fun p => ⟨?_,?_,?_⟩⟩
  · intro i
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,l,t,d⟩ := many q
    obtain ⟨s,k,j,m⟩ := (some_at ..).mp ((ok t).total i) r d
    exact ⟨s,k.trans l,j,use t i j s (k.trans d) m⟩
  · intro j
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,l,t,d⟩ := many q
    obtain ⟨s,k,i,m⟩ := (some_at ..).mp ((ok t).onto j) r d
    exact ⟨s,k.trans l,i,use t i j s (k.trans d) m⟩
  · intro q _ i k j l x y
    obtain ⟨r,d,t,c,m⟩ := (some_at ..).mp x q le_rfl
    obtain ⟨s,v,w,b,n⟩ := (some_at ..).mp y r d
    obtain ⟨o,u,h⟩ := b s le_rfl
    obtain ⟨z,a,f⟩ := c o (u.trans v)
    have eq : t = w := Subtype.ext (by
      by_contra ne
      exact anti t.property w.property ne ⟨z,f,a.trans h⟩)
    subst w
    exact (ok t).exactEq z f i k j l (Value.down _ (a.trans (u.trans v)) m)
      (Value.down _ (a.trans u) n)

end Continuum.Preparation.Batch
end
