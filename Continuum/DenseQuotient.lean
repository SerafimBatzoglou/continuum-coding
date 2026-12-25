import Continuum.QuotientPoints
import Continuum.DenseProjection

/-! # Restricting a quotient to a dense suborder -/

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


namespace Dense
variable {D : Set R} (d : ∀ x, ∃ y ∈ D, y ≤ x)

def restrict (π : Projection R P) (d : ∀ x, ∃ y ∈ D, y ≤ x) : Projection D P where
  proj x := π.proj x.val
  mono _ _ h := π.mono h
  lift x p l := by
    obtain ⟨y,k,m⟩ := π.lift _ _ l
    obtain ⟨z,b,e⟩ := d y
    exact ⟨⟨z,b⟩,e.trans k,(π.mono e).trans m⟩

theorem chain (h : π.QuotientCC μ) : (restrict π d).QuotientCC μ := by
  classical
  intro p X active bad
  let Y (i : Index μ) (r : R) := if m : r ∈ D then X i ⟨r,m⟩ else ⊥
  have eq (i) (x : D) : Y i x.val = X i x := by simp [Y,x.property]
  have back (i x q) (m : (Y i x).atCond q) : ∃ t : D, t.val = x ∧ (X i t).atCond q := by
    by_cases hx : x ∈ D
    · exact ⟨⟨x,hx⟩,rfl,(eq i ⟨x,hx⟩) ▸ m⟩
    · simp only [Y,dite_eq_right hx] at m
      exact False.elim m
  obtain ⟨q,l,a,g⟩ := h p Y (by
    intro q l i x m
    obtain ⟨t,rfl,b⟩ := back i x q m
    exact active q l i t b) (by
    intro q l i j ne x y m n z u v e
    obtain ⟨s,rfl,m'⟩ := back i x q m
    obtain ⟨t,rfl,n'⟩ := back j y q n
    obtain ⟨b,k,w⟩ := e q le_rfl
    obtain ⟨r,rq,rr⟩ := π.lift z b w
    obtain ⟨o,od,or'⟩ := d r
    let c : D := ⟨o,od⟩
    have oq := (π.mono or').trans (rr.trans k)
    exact bad _ (oq.trans l) i j ne s t (Value.down _ oq m') (Value.down _ oq n') c
      (or'.trans (rq.trans u)) (or'.trans (rq.trans v)) (le_cone.mp le_rfl))
  refine ⟨q,l,a,fun r k i x m => g r k i x.val ?_⟩
  rwa [eq]


def along (d : ∀ x, ∃ y ∈ D, y ≤ x) : Projection D R where
  proj := Subtype.val
  mono _ _ h := h
  lift _ r h := by
    obtain ⟨s,m,l⟩ := d r
    exact ⟨⟨s,m⟩,l.trans h,l⟩

def returnMap (d : ∀ x, ∃ y ∈ D, y ≤ x) : DenseProjection R D where
  graph x y := x = y.val
  total x := by
    obtain ⟨s,m,l⟩ := d x
    exact ⟨s,l,⟨s,m⟩,rfl⟩
  mono := by rintro _ _ _ _ rfl rfl h; exact h
  lift := by rintro _ _ rfl x h; exact ⟨_,h,x,le_rfl,rfl⟩

include d in
theorem enumerate (h : Enumerates D κ μ) : Enumerates R κ μ := by
  obtain ⟨F,hit⟩ := h
  refine ⟨fun i j => (returnMap d).read (F i j),fun X r => ?_⟩
  obtain ⟨s,m,l⟩ := d r
  obtain ⟨u,k,i,e⟩ := hit (fun j => pull (along d) (X j)) ⟨s,m⟩
  refine ⟨u.val,le_trans k l,i,fun j v f => ?_⟩
  have eq (a : D) (w : a.val ≤ u.val) :
      ((returnMap d).read (F i j)).atCond a.val ↔ (X j).atCond a.val :=
    ((returnMap d).test (s := a) rfl _).trans (e j a w)
  constructor
  · intro t
    apply Value.regular
    intro b g
    obtain ⟨z,c,n⟩ := d b
    exact ⟨z,n,(eq ⟨z,c⟩ (n.trans (g.trans f))).mp (Value.down _ (n.trans g) t)⟩
  · intro t
    apply Value.regular
    intro b g
    obtain ⟨z,c,n⟩ := d b
    exact ⟨z,n,(eq ⟨z,c⟩ (n.trans (g.trans f))).mpr (Value.down _ (n.trans g) t)⟩

end Dense

end Continuum.Preparation.Batch
end
