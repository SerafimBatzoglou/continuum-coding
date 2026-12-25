import Continuum.BoardClubs

/-! # The generic table records the input names on the adjusted interval -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


namespace Sheet
variable {a c : Sheet E D}


theorem at_write (m : (a.ink i j x).atCond a.first) :
    (written E D i j x).atCond a := by
  intro c l
  have h := (a.bounded _ le_rfl _ _ _ m).1
  exact ⟨_,le_rfl,(l.rows i h j x _ le_rfl).mpr (Value.down _ l.first m)⟩

variable [Nonempty (Sheet E D)]

theorem records (mc : Jech615) (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b)) :
    Records (written E D) (fun b => pull (prior E D) (D b)) := by
  refine ⟨written_single,?_⟩
  intro b x
  rw [← Table.pull_lit]
  intro a m c l
  refine ⟨c,le_rfl,moveEnum (prior E D) (E b),visitsOf E D b,(bij b _).lift _,
    visit_club reg cp bij b c,?_⟩
  intro i s k v
  apply (some_at ..).mpr
  intro t d
  obtain ⟨w,g,u,h,e⟩ := v t d
  obtain ⟨p,z,j,n⟩ := (some_at ..).mp (column_total mc (points_preserve reg cp) (bij b) i
    w.first) _ le_rfl
  have wa := g.trans (d.trans (k.trans l))
  have bit : (lit (D b) x).atCond p :=
    Value.down (lit (D b) x) (z.trans wa.first) m
  have ink := w.mark b u i h p z (Value.down _ z e) j x n bit
  exact ⟨w.move p z,(w.move_le p z).trans g,j,
    column_pull (prior E D) (E b) i j _ n,at_write (a := w.move p z) ink⟩

theorem projected_exact {R : Type} [Preorder R] [Nonempty R]
    (mc : Jech615) (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b)) (π : Projection R (Sheet E D))
    (points : ClosurePoints κ R) (b : Address κ μ) (x : Bool) :
    readValue (projectBoard π (written E D)) b x =
      lit (pull π (pull (prior E D) (D b))) x :=
  ((records mc reg cp bij).lift π).exact reg points
    (fun b => moveEnum π (moveEnum (prior E D) (E b)))
    (fun b _ => ((bij b _).lift _).lift _) _ _

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
