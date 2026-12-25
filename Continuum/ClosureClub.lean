import Continuum.AdjustedRegularity

/-! # The named club of simultaneous closure points -/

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


/-- Closure points above a fixed starting point. The partial maps
are allowed to be new and their domains can vary by condition. -/
def closedUnder (D : I → Index κ → Index κ → P → Prop) (p : P) (a : Index κ) :=
  ∀ i u, u < a → ∀ v q, q ≤ p → D i u v q → v < a

def closureClub (D : I → Index κ → Index κ → P → Prop) (o : Index κ) : Name κ P :=
  fun a => Value.const P (o < a) ⊓ Value.close (fun p => closedUnder D p a)

variable {D : I → Index κ → Index κ → P → Prop} {o u : Index κ}

theorem closureClub_at (down : ∀ i u v p q, q ≤ p → D i u v p → D i u v q) :
    (closureClub D o u).atCond p ↔ o < u ∧ closedUnder D p u := by
  constructor
  · refine fun h => ⟨h.1,?_⟩
    intro i a l b q k m
    obtain ⟨t,d,c⟩ := h.2 q k
    exact c i a l b t le_rfl (down i a b _ _ d m)
  · exact fun h => ⟨h.1,fun q l => ⟨q,le_rfl,fun i a d b r k => h.2 i a d b r (k.trans l)⟩⟩

theorem closureClub_club (cp : ClosurePoints κ P) (small : #I < κ)
    (down : ∀ i u v p q, q ≤ p → D i u v p → D i u v q)
    (one : ∀ i u v w p q, D i u v p → D i u w q → Compatible p q → v = w)
    (p : P) (o : Index κ) : ClubAt (closureClub D o) p := by
  constructor
  · intro a
    apply (some_at ..).mpr
    intro q _
    obtain ⟨r,l,b,h,m⟩ := cp I small D one q (max a o)
    exact ⟨r,l,⟨b,(le_max_left _ _).trans h.le⟩,(closureClub_at down).mpr
      ⟨(le_max_right _ _).trans_lt h,m⟩⟩
  · intro q _ a ne app
    apply (closureClub_at down).mpr
    obtain ⟨_,_,j,w⟩ := (some_at ..).mp ne q le_rfl
    refine ⟨((closureClub_at down).mp w).1.trans j.property,?_⟩
    intro i u l v t k m
    obtain ⟨r,d,b,g⟩ := (some_at ..).mp (app u l) t k
    exact (((closureClub_at down).mp g).2 i u b.property.1 v r le_rfl
      (down i u v _ _ d m)).trans b.property.2

end Continuum.Preparation.Batch
end
