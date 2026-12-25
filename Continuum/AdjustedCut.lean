import Continuum.CollectedLabels

/-! # Preservation of the full internal hereditary interpretation across the quotient -/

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


open Fol Language
variable [Nonempty R]

theorem Iterated.quotient_domain (it : Iterated n P) (lt : i < n)
    (size : DenseSize (width (i+1)) R) (cc : π.QuotientCC (height (i+1))) (x : Obj R) :
    SmallName.Internal.small x (ground R (height i).ord) = x ∈ᴮ domain (width i) R :=
  adjusted_size (infinite _) (height_le _) (it.quotient_collect lt size cc)
    (fun _ sz => (it.data.collapsed _ lt.le _ sz).map (Hits.transfer π)) x

theorem Iterated.quotient_overH (it : Iterated n P) (lt : i < n)
    (low : ∀ j < i, Preserved R (height (j+1)))
    (size : DenseSize (width (i+1)) R) (cc : π.QuotientCC (height (i+1)))
    {U E : Type} [Fintype U] [Fintype E] (φ : PiTwo U E) (r : R) :
    forcedAt r (overH i φ) ↔ forces (width i) r φ := by
  have lev := it.retain lt low cc
  unfold forcedAt forced_in
  rw [overH_by (ground R (height i).ord) _ (fun y =>
    lev.identify (Nat.le_succ _) (DVec.cons y DVec.nil) 0)
    (it.quotient_domain lt size cc),le_cone,domain_iff]

theorem quotient_large (rules : Fact3) (a : Large.Inamdar23) (b : Large.Inamdar29)
    (size : DenseSize (width (i+1)) R) {δ : Cardinal.{0}} (h : Large.Supercompact δ) :
    height (i+1) < δ ∧ Large.SupercompactAfter δ R :=
  ⟨(height_le _).trans_lt (width_lt (a _ h) _),
    Large.after_small rules a b h size (width_lt (a _ h) _)⟩

end Continuum.Preparation.Batch
end
