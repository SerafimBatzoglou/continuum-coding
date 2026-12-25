import Continuum.DenseQuotient
import Continuum.PreliminaryForcing

/-! # Preserving the top power equality through a dense quotient of adjusted size -/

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


/-- The antichains used to read a subset can be new over the
unadjusted ground. We require the chain condition only in the quotient. -/
theorem Iterated.keep_power (it : Iterated n P) (lt : i < n)
    (size : DenseSize (width (i+1)) R) (cc : π.QuotientCC (height (i+1))) :
    Enumerates R (height i) (height (i+1)) := by
  obtain ⟨D,sz,d⟩ := size
  have l : #(Index (height i)) < height (i+1) :=
    (mk_ord_toType _).trans_lt ((height_le i).trans_lt (Order.lt_succ _))
  obtain ⟨H⟩ := it.data.collapsed (i+1) lt _ sz
  have reg := height_reg i
  obtain ⟨U,h⟩ := H.book reg (it.points i) l (Dense.chain d cc)
    (fun b => it.data.matrices lt l (Index.small b))
  exact Dense.enumerate d (Enumerates.of_small
    (Iteration.ListName.prod reg.unct.le (mk_ord_toType _).le (mk_ord_toType _).le) U h)

theorem Iterated.retain (it : Iterated n P) (lt : i < n)
    (low : ∀ j < i, Preserved R (height (j+1))) (cc : π.QuotientCC (height (i+1))) :
    AdjustedLevels R i := by
  constructor
  · intro j l
    rcases l.eq_or_lt with rfl|k
    · exact points_preserve (height_reg _) (lift_points (it.points _) cc)
    · exact low _ k
  · intro j l I sz
    exact (it.data.collapsed j (l.trans lt.le) I sz).map (Hits.transfer π)

open Fol
variable [Nonempty R]

theorem Iterated.keep_equality (it : Iterated n P) (lt : i < n)
    (low : ∀ j < i, Preserved R (height (j+1)))
    (size : DenseSize (width (i+1)) R) (cc : π.QuotientCC (height (i+1))) :
    boolean_realize_sentence (_root_.V (Value R)) (powerEq i (i+1)) = ⊤ :=
  (it.retain lt low cc).gch i le_rfl (it.keep_power lt size cc)

end Continuum.Preparation.Batch
end
