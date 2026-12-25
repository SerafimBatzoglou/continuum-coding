import Continuum.QuotientMatrices

/-! # Closure points and regularity after a chain condition in the adjusted universe -/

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


theorem lift_points (cp : ClosurePoints μ P) (cc : π.QuotientCC μ) :
    ClosurePoints μ R := by
  intro I sz F single r b
  let D (i : I) (u a : Index μ) (p : P) :=
    ∃ x, p ≤ π.proj x ∧ F i u a x
  have down : ∀ i u a x y, y ≤ x → D i u a x → D i u a y := by
    rintro i u a x y l ⟨t,k,m⟩
    exact ⟨t,l.trans k,m⟩
  have each (i : I) (u : Index μ) (p : P) :
      ∃ y ≤ p, ∃ b, ∀ z ≤ y, ∀ a, D i u a z → a < b := by
    let G (a : Index μ) (x : R) := cone (π.proj x) ⊓ Value.const P (F i u a x)
    obtain ⟨q,l,c,h⟩ := cc p G (fun _ _ _ _ m => m.1) (by
      intro z _ a d ne x y m n t tx ty _
      exact ne (single _ _ _ _ _ _ m.2 n.2 ⟨t,tx,ty⟩))
    refine ⟨q,l,c,?_⟩
    rintro z d a ⟨x,k,m⟩
    exact h z d a x ⟨fun _ t => ⟨_,le_rfl,t.trans k⟩,m⟩
  obtain ⟨p,l,c,h,g⟩ := bound_triangle cp sz D down each (π.proj r) b
  obtain ⟨s,k,e⟩ := π.lift _ _ l
  exact ⟨s,k,c,h,fun i u m a x f y =>
    g (π.proj x) ((π.mono f).trans e) i u m a ⟨x,le_rfl,y⟩⟩

theorem points_preserve (reg : RegularHeight μ) (cp : ClosurePoints μ P) :
    Preserved P μ := by
  intro α l p f total single onto
  apply regular_in reg cp α l p f total single
  intro j
  apply (some_at ..).mpr
  intro q d
  obtain ⟨r,k,i,h⟩ := (some_at ..).mp (onto j) q d
  exact ⟨r,k,i,pick_at (⟨j,Set.mem_Ici.mpr le_rfl⟩ : Set.Ici j) h⟩

end Continuum.Preparation.Batch
end
