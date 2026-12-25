import Continuum.TopAssignment

/-! # Appending a separated row to a partial table -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


/-- A strict prefix. Visits for an address in the enlarged support
may still be empty. Closure at the next height is not required. -/
structure Prefix (E : Books κ μ P) (D : Address κ μ → Value P)
    (p : P) (S : Set (Address κ μ)) (h : Index κ) where
  limit : Index κ
  ink : Board κ P
  visits : Address κ μ → Name κ P
  bounded : ∀ q ≤ p, ∀ i < h, ∀ j x, (ink i j x).atCond q → j < limit
  single : ∀ q ≤ p, ∀ i < h, ∀ j x y, (ink i j x).atCond q → (ink i j y).atCond q → x = y
  closed : ∀ b ∈ S, ∀ i < h, ClosedTo p i (visits b)
  mark : ∀ b ∈ S, ∀ i < h, ∀ q ≤ p, (visits b i).atCond q →
    ∀ j x, (column (E b) i j).atCond q → (lit (D b) x).atCond q → (ink i j x).atCond q

namespace Prefix

variable (z : Prefix E D p S h)

def row (z : Prefix E D p S h) : Board κ P :=
  fun i j x => if i < h then z.ink i j x else
    if i = h then assignment E D S h j x else ⊥

def visit (z : Prefix E D p S h) (b : Address κ μ) : Name κ P :=
  fun i => if i < h then z.visits b i else Value.const P (i = h)

theorem visit_closed (m : b ∈ S) (l : q ≤ p) : ClosedTo q h (z.visit b) := by
  intro r d i t start app
  rcases t.eq_or_lt with rfl|lt
  · simp only [visit,lt_self_iff_false,ite_false]
    exact trivial
  rw [visit,ite_eq_left lt]
  apply z.closed b m i lt r (d.trans l) i le_rfl
  · apply (some_at ..).mpr
    intro v k
    obtain ⟨t,a,j,f⟩ := (some_at ..).mp start v k
    rw [visit,ite_eq_left (lt_trans j.property lt)] at f
    exact ⟨t,a,j,f⟩
  · intro j g
    apply (some_at ..).mpr
    intro v k
    obtain ⟨t,a,u,f⟩ := (some_at ..).mp (app j g) v k
    rw [visit,ite_eq_left (u.property.2.trans lt)] at f
    exact ⟨t,a,u,f⟩


def finish (bij : ∀ b p, BijAt p (E b)) (sz : #S < κ)
    (l : q ≤ p) (sep : SeparatedAt E S h q) (t : Index κ)
    (lim : ∀ r ≤ q, ∀ j x, (assignment E D S h j x).atCond r → j < t) :
    Sheet E D where
  first := q
  height := h
  limit := max z.limit t
  support := S
  small := sz
  ink := z.row
  visits := z.visit
  bounded := by
    intro r k i j x m
    rw [row] at m
    split at m
    · rename_i a
      exact ⟨a.le,(z.bounded r (k.trans l) i a j x m).trans_le (le_max_left _ _)⟩
    split at m
    · rename_i a
      exact ⟨a.le,(lim r k j x m).trans_le (le_max_right _ _)⟩
    exact False.elim m
  single := by
    intro r k i j x y m n
    by_cases a : i < h
    · rw [row,ite_eq_left a] at m n
      exact z.single r (k.trans l) i a j x y m n
    rw [row,ite_eq_right a] at m n
    split at m
    · rename_i e
      rw [ite_eq_left e] at n
      exact assignment_single bij (SeparatedAt_down sep k) m n
    exact False.elim m
  closed _ m := z.visit_closed m l
  top := by
    intro b _
    rw [visit,ite_eq_right (lt_irrefl _)]
    exact rfl
  mark := by
    intro b m i a r k g j x v w
    rcases a.eq_or_lt with rfl|lt
    · rw [row,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
      exact TableOrder.mark m v w
    rw [row,ite_eq_left lt]
    rw [visit,ite_eq_left lt] at g
    exact z.mark b m i lt r (k.trans l) g j x v w
  sep := sep

end Prefix

end Continuum.Preparation.Batch.TableOrder
end
