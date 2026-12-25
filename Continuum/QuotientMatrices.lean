import Continuum.ActiveLabels
import Continuum.BitArrays

/-! # Simultaneous reading of arbitrary quotient names by bounded bit matrices -/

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


namespace Hits
variable (H : Hits P μ R)

def read (π : Projection R P) {b : Index μ} (B : I → Set.Iio b → Value P) (i : I) :=
  Value.close fun x : R => ∃ (a : Set.Iio b) (t : R),
    x ≤ t ∧ (H.R a.val t).atCond (π.proj x) ∧ (B i a).atCond (π.proj x)

theorem compress (reg : RegularHeight μ) (cp : ClosurePoints μ P) (sz : #I < μ)
    (cc : π.QuotientCC μ) (X : I → Value R) (r : R) :
    ∃ s ≤ r, ∃ (b : Index μ) (W : I → Set.Iio b → Value P),
      ∀ (B : I → Set.Iio b → Value P) (u : R), u ≤ s →
        (∀ i a, Same (π.proj u) (B i a) (W i a)) →
        ∀ i, Same u (H.read π B i) (X i) := by
  choose T sub anti pred using fun i => antichain {x | (X i).atCond x}
  obtain ⟨p,l,b,g⟩ := H.bound reg cp sz cc T anti (π.proj r)
  obtain ⟨s,k,e⟩ := π.lift _ _ l
  let W (i : I) (a : Set.Iio b) := ⨆ x : R, H.active π (T i) a.val x
  refine ⟨s,k,b,W,?_⟩
  intro B u d h i v z
  constructor
  · intro m
    apply Value.regular
    intro w f
    obtain ⟨t,c,a,x,tx,lab,y⟩ := m w f
    have tv := c.trans f
    have n := (h i a _ (π.mono (tv.trans z))).mp y
    obtain ⟨q,j,o,o'⟩ := (some_at ..).mp n _ le_rfl
    have xo := H.single _ x o q (Value.down _ j lab) o'.1.1.1
    subst o
    exact ⟨t,c,Value.down _ tx (sub i o'.2)⟩
  · intro m w f
    obtain ⟨x,xt,y,yw,yx⟩ := pred i w (Value.down _ f m)
    obtain ⟨q,j,a,t⟩ := H.first_onto x (π.proj y)
    obtain ⟨o,oy,oq⟩ := π.lift _ _ j
    have ox := oy.trans yx
    have ou := (oy.trans yw).trans (f.trans z)
    have active : (H.active π (T i) a x).atCond (π.proj o) :=
      ⟨⟨Value.down _ oq t,fun _ k => ⟨_,le_rfl,k.trans (π.mono ox)⟩⟩,xt⟩
    let a' : Set.Iio b := ⟨a,g _ ((π.mono (ou.trans d)).trans e) i a x active⟩
    exact ⟨o,oy.trans yw,a',x,ox,active.1.1.1,
      (h i a' _ (π.mono ou)).mpr (pick_at x active)⟩

end Hits



/-- The book of quotient names is fixed before the subset is given.
The first coordinate of the book bounds all active antichain labels.
The second names the resulting bit matrix over P. -/
theorem Hits.book (H : Hits P μ R) (reg : RegularHeight μ) (cp : ClosurePoints μ P)
    (sz : #I < μ) (cc : π.QuotientCC μ)
    (lists : ∀ b : Index μ, ListsBits P I (Set.Iio b) μ) :
    ∃ U : Index μ × Index μ → I → Value R, ∀ (X : I → Value R) (r : R),
      ∃ u ≤ r, ∃ j, ∀ i, Same u (U j i) (X i) := by
  choose B all using lists
  refine ⟨fun j => H.read π (B j.1 j.2),fun X r => ?_⟩
  obtain ⟨s,k,b,W,h⟩ := H.compress reg cp sz cc X r
  obtain ⟨p,l,j,e⟩ := all b W (π.proj s)
  obtain ⟨u,d,c⟩ := π.lift s p l
  exact ⟨u,d.trans k,(b,j),h _ u d (fun i a q f => e i a q (f.trans c))⟩

end Continuum.Preparation.Batch
end
