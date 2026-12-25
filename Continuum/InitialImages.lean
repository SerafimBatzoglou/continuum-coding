import Continuum.ClosureClub
import Continuum.AdjustedAddresses

/-! # Transport of named initial images at closure points -/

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


variable {E : Index κ → I → Value P} {F : Index κ → J → Value P}
    {u v w : Index κ} {f : I → J}

def imageBefore (E : Index κ → I → Value P) (a : Index κ) (x : I) :=
  ⨆ i : Iio a, E i.val x

def transport (E : Index κ → I → Value P) (F : Index κ → J → Value P)
    (f : I → J) (u v : Index κ) (p : P) :=
  ∃ x, (E u x).atCond p ∧ (F v (f x)).atCond p

theorem transport_down (l : q ≤ p) (m : transport E F f u v p) : transport E F f u v q := by
  obtain ⟨x,y,z⟩ := m
  exact ⟨x,Value.down _ l y,Value.down _ l z⟩

theorem transport_one (e : ∀ p, BijAt p E) (g : ∀ p, BijAt p F)
    (m : transport E F f u v p) (n : transport E F f u w q) (h : Compatible p q) :
    v = w := by
  obtain ⟨t,l,k⟩ := h
  obtain ⟨x,a,b⟩ := transport_down l m
  obtain ⟨y,c,d⟩ := transport_down k n
  have eq := ((e t).exactEq t le_rfl _ _ _ _ a c).mp rfl
  subst y
  exact ((g t).exactEq t le_rfl _ _ _ _ b d).mpr rfl

theorem image_moves (g : ∀ p, BijAt p F)
    (stable : ∀ i, i < u → ∀ j q, q ≤ p → transport E F f i j q → j < u)
    (m : (imageBefore E u a).atCond p) : (imageBefore F u (f a)).atCond p := by
  apply (some_at ..).mpr
  intro q l
  obtain ⟨s,k,i,x⟩ := (some_at ..).mp m q l
  obtain ⟨t,d,j,y⟩ := (some_at ..).mp ((g s).onto (f a)) s le_rfl
  have b := stable i.val i.property j t (d.trans (k.trans l)) ⟨a,Value.down _ d x,y⟩
  exact ⟨t,d.trans k,⟨j,b⟩,y⟩

theorem enumerations_agree (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (E F : Index κ → I → Value P) (e : ∀ p, BijAt p E) (g : ∀ p, BijAt p F) :
    ∃ c : Name κ P, (∀ p, ClubAt c p) ∧ ∀ i p, (c i).atCond p →
      ∀ x, Same p (imageBefore E i x) (imageBefore F i x) := by
  let D (b : Bool) := if b then transport E F id else transport F E id
  have down : ∀ b u v p q, q ≤ p → D b u v p → D b u v q := by
    rintro (_|_) u v p q l
    · exact transport_down l
    · exact transport_down l
  have one : ∀ b u v w p q, D b u v p → D b u w q → Compatible p q → v = w := by
    rintro (_|_) u v w p q
    · exact transport_one g e
    · exact transport_one e g
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  refine ⟨closureClub D o,fun p => closureClub_club cp (mk_lt_aleph0.trans reg.unct)
    down one p o,?_⟩
  intro i p m x q l
  have h := ((closureClub_at down).mp (Value.down _ l m)).2
  exact ⟨image_moves (E := E) (f := id) g (h true),image_moves (E := F) (f := id) e (h false)⟩

end Continuum.Preparation.Batch
end
