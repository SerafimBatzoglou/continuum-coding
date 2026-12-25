import Continuum.AdjustedRegularity

/-! # One bound on a short family of locally bounded sets in a forcing extension -/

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


theorem bound_triangle (cp : ClosurePoints μ P) (sz : #I < μ)
    (D : I → Index μ → Index μ → P → Prop)
    (down : ∀ i u a x y, y ≤ x → D i u a x → D i u a y)
    (one : ∀ i u x, ∃ y ≤ x, ∃ b, ∀ z ≤ y, ∀ a, D i u a z → a < b)
    (p : P) (o : Index μ) :
    ∃ q ≤ p, ∃ b > o, ∀ z ≤ q, ∀ i u, u < b → ∀ a, D i u a z → a < b := by
  let S (i : I) (u : Index μ) := {y : P | ∃ b, ∀ z ≤ y, ∀ a, D i u a z → a < b}
  choose T sub anti pred using fun i u => antichain (S i u)
  choose k below using fun i u (t : T i u) => sub i u t.property
  let G (i : I) (u a : Index μ) (x : P) := ∃ t, x ≤ t.val ∧ k i u t = a
  have fn : ∀ i u j l x y, G i u j x → G i u l y → Compatible x y → j = l := by
    rintro i u j l x y ⟨t,d,rfl⟩ ⟨w,e,rfl⟩ ⟨v,m,n⟩
    have h : t = w := Subtype.ext (by
      by_contra ne
      exact anti i u t.property w.property ne ⟨v,m.trans d,n.trans e⟩)
    rw [h]
  obtain ⟨q,l,b,g,h⟩ := cp I sz G fn p o
  refine ⟨q,l,b,g,?_⟩
  intro z d i u lt a m
  obtain ⟨y,e,v⟩ := one i u z
  obtain ⟨w,j,r,c,f⟩ := pred i u y v
  let t : T i u := ⟨w,j⟩
  exact (below i u t r f a (down i u a z r (c.trans e) m)).trans
    (h i u lt _ r (c.trans (e.trans d)) ⟨t,f,rfl⟩)

/-- Each row of D is bounded on a dense family of cones. Closure
points let us pick one bound valid for all rows without deciding the
individual bounds or requiring any closure of P. -/
theorem bound_rows (reg : RegularHeight μ) (cp : ClosurePoints μ P) (sz : #I < μ)
    (D : I → Index μ → P → Prop)
    (down : ∀ i a x y, y ≤ x → D i a x → D i a y)
    (one : ∀ i x, ∃ y ≤ x, ∃ b, ∀ z ≤ y, ∀ a, D i a z → a < b) (p : P) :
    ∃ q ≤ p, ∃ b, ∀ z ≤ q, ∀ i a, D i a z → a < b := by
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  obtain ⟨q,l,b,g,h⟩ := bound_triangle cp sz (fun i _ => D i)
    (fun i _ => down i) (fun i _ => one i) p o
  exact ⟨q,l,b,fun z d i => h z d i o g⟩

end Continuum.Preparation.Batch
end
