import Continuum.SeparatedImages

/-! # The order transported back along a named enumeration -/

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


open FiniteHeight.Values (Jech615 RealizesRelation FoundedAt ExtensionalAt downSequence)
variable {E : Index κ → I → Value P} {u v w : Index κ}


variable [LinearOrder I]

def induced (E : Index κ → I → Value P) (u : Index κ) (i j : Iio u) :=
  ⨆ x, ⨆ y, E i.val x ⊓ E j.val y ⊓ Value.const P (x < y)

theorem induced_at (bij : ∀ p, BijAt p E) {x y : I} {i j : Iio u}
    (a : (E i.val x).atCond p) (b : (E j.val y).atCond p) :
    (induced E u i j).atCond p ↔ x < y := by
  refine ⟨?_,fun lt => pick_at x (pick_at y ⟨⟨a,b⟩,lt⟩)⟩
  intro m
  obtain ⟨q,l,t,g⟩ := (some_at ..).mp m p le_rfl
  obtain ⟨r,d,s,⟨h,k⟩,w⟩ := (some_at ..).mp g q le_rfl
  obtain rfl := ((bij r).exactEq r le_rfl _ _ _ _ (Value.down _ (d.trans l) a) h).mp rfl
  obtain rfl := ((bij r).exactEq r le_rfl _ _ _ _ (Value.down _ (d.trans l) b) k).mp rfl
  exact w

theorem induced_ext (bij : ∀ p, BijAt p E) (u : Index κ) (p : P) :
    ExtensionalAt p (induced E u) := by
  intro q _ i j h
  obtain ⟨r,l,x,a⟩ := (some_at ..).mp ((bij q).total i.val) q le_rfl
  obtain ⟨s,k,y,b⟩ := (some_at ..).mp ((bij r).total j.val) r le_rfl
  have a' := Value.down _ k a
  rcases lt_trichotomy x y with lt|eq|lt
  · have m := (h i s (k.trans l)).mpr ((induced_at bij a' b).mpr lt)
    exact (lt_irrefl _ ((induced_at bij a' a').mp m)).elim
  · exact Subtype.ext (((bij s).exactEq s le_rfl _ _ _ _ a' b).mpr eq)
  · have m := (h j s (k.trans l)).mp ((induced_at bij b a').mpr lt)
    exact (lt_irrefl _ ((induced_at bij b b).mp m)).elim

theorem induced_trans (bij : ∀ p, BijAt p E) {i j k : Iio u}
    (a : (induced E u i j).atCond p) (b : (induced E u j k).atCond p) :
    (induced E u i k).atCond p := by
  apply Value.regular
  intro q l
  obtain ⟨r,d,x,h⟩ := (some_at ..).mp a q l
  obtain ⟨s,f,y,⟨v,w⟩,e⟩ := (some_at ..).mp h r le_rfl
  obtain ⟨t,g,z,n⟩ := (some_at ..).mp ((bij s).total k.val) s le_rfl
  have ts := g.trans (f.trans d)
  have yz : y < z := (induced_at bij (Value.down _ g w) n).mp (Value.down _ (ts.trans l) b)
  exact ⟨t,ts,(induced_at bij (Value.down _ g v) n).mpr (lt_trans e yz)⟩



theorem induced_founded [WellFoundedLT I] (bij : ∀ p, BijAt p E) (u : Index κ) (p : P) :
    FoundedAt p (induced E u) := by
  intro q _ f _ h
  simp only [downSequence,inf_at,all_at,imp_at,some_at] at h
  let S : Set I := {x | ∃ r ≤ q, ∃ n i, (f n i).atCond r ∧ (E i.val x).atCond r}
  have ne : S.Nonempty := by
    obtain ⟨r,k,i,g⟩ := h.1 0 q le_rfl
    obtain ⟨s,d,x,e⟩ := (some_at ..).mp ((bij r).total i.val) r le_rfl
    exact ⟨x,s,d.trans k,0,i,Value.down _ d g,e⟩
  let w := wellFounded_lt (α := I)
  obtain ⟨r,k,n,i,a,b⟩ := show w.min S ne ∈ S from w.min_mem S ne
  obtain ⟨s,d,j,g⟩ := h.1 (n+1) r k
  obtain ⟨t,l,y,v⟩ := (some_at ..).mp ((bij s).total j.val) s le_rfl
  have e := h.2 n i j r k a s d g
  have lt := (induced_at bij v (Value.down _ (l.trans d) b)).mp (Value.down _ l e)
  exact w.not_lt_min S ⟨t,l.trans (d.trans k),n+1,j,Value.down _ l g,v⟩ lt

end Continuum.Preparation.Batch
end
