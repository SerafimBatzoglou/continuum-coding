import Continuum.SimultaneousBounds

/-! # Bounding the active quotient conditions of a family of antichains -/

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

def first (a : Index μ) (r : R) :=
  H.R a r ⊓ (⨆ b : Set.Iio a, H.R b.val r)ᶜ

omit [Preorder R] in
theorem first_onto (r : R) (p : P) :
    ∃ q ≤ p, ∃ a, (H.first a r).atCond q := by
  let S := {i | ∃ q ≤ p, (H.R i r).atCond q}
  obtain ⟨q,l,i,t⟩ := H.onto r p
  have ne : S.Nonempty := ⟨i,q,l,t⟩
  let w := wellFounded_lt (α := Index μ)
  obtain ⟨u,k,b⟩ := show w.min S ne ∈ S from w.min_mem S ne
  refine ⟨u,k,_,b,?_⟩
  intro v d m
  obtain ⟨z,g,j,e⟩ := (some_at ..).mp m v le_rfl
  exact w.not_lt_min S (x := j.val) ⟨z,g.trans (d.trans k),e⟩ j.property

omit [Preorder R] in
theorem first_unique {a b : Index μ} (x : (H.first a r).atCond p)
    (y : (H.first b r).atCond p) : a = b := by
  rcases lt_trichotomy a b with l|l|l
  · exact (y.2 p le_rfl (pick_at (⟨a,l⟩ : Set.Iio b) x.1)).elim
  · exact l
  · exact (x.2 p le_rfl (pick_at (⟨b,l⟩ : Set.Iio a) y.1)).elim

def active (π : Projection R P) (T : Set R) (a : Index μ) (x : R) :=
  H.first a x ⊓ cone (π.proj x) ⊓ Value.const P (x ∈ T)

theorem bound (reg : RegularHeight μ) (cp : ClosurePoints μ P) (sz : #I < μ)
    (cc : π.QuotientCC μ) (T : I → Set R) (anti : ∀ i, (T i).Pairwise Incompatible) (p : P) :
    ∃ q ≤ p, ∃ b, ∀ z ≤ q, ∀ i a x, (H.active π (T i) a x).atCond z → a < b := by
  let D (i : I) (a : Index μ) (z : P) := ∃ x, (H.active π (T i) a x).atCond z
  apply bound_rows reg cp sz D (by
    rintro i a x y k ⟨w,t⟩
    exact ⟨w,Value.down _ k t⟩) _ p |>.imp
  · intro q
    rintro ⟨l,b,h⟩
    exact ⟨l,b,fun z d i a x m => h z d i a ⟨x,m⟩⟩
  · intro i x
    obtain ⟨q,l,b,g⟩ := cc x (H.active π (T i)) (fun _ _ _ _ m => m.1.2) (by
      intro t _ a b ne u v m n z d e _
      have eq : u = v := by
        by_contra h
        exact anti i m.2 n.2 h ⟨z,d,e⟩
      subst v
      exact ne (H.first_unique m.1.1 n.1.1))
    exact ⟨q,l,b,by rintro z d a ⟨u,m⟩; exact g z d a u m⟩

end Hits

end Continuum.Preparation.Batch
end
