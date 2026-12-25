import Continuum.BoardPrefix

/-! # Extending the support and leaving intermediate visits empty -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


namespace Prefix

def Keeps (z : Prefix E D p S h) (a : Sheet E D) :=
  p ≤ a.first ∧ a.support ⊆ S ∧ a.height < h ∧
    (∀ i ≤ a.height, ∀ j x, Same p (z.ink i j x) (a.ink i j x)) ∧
    ∀ b ∈ a.support, ∀ i ≤ a.height, Same p (z.visits b i) (a.visits b i)

theorem finish_le (z : Prefix E D p S h) (a : Sheet E D) (e : z.Keeps a)
    (bij : ∀ b p, BijAt p (E b)) (sz : #S < κ)
    (l : q ≤ p) (sep : SeparatedAt E S h q) (t : Index κ)
    (lim : ∀ r ≤ q, ∀ j x, (assignment E D S h j x).atCond r → j < t) :
    z.finish bij sz l sep t lim ≤ a := by
  obtain ⟨m,sub,lt,f,g⟩ := e
  refine ⟨l.trans m,sub,lt.le,?_,?_⟩
  · intro i k j x r d
    change (z.row i j x).atCond r ↔ _
    rw [row,ite_eq_left (k.trans_lt lt)]
    exact f i k j x r (d.trans l)
  · intro b a i k r d
    change (z.visit b i).atCond r ↔ _
    rw [visit,ite_eq_left (k.trans_lt lt)]
    exact g b a i k r (d.trans l)

end Prefix

namespace Sheet

open scoped Classical

def padded (a : Sheet E D) (b : Address κ μ) : Name κ P :=
  fun i => if b ∈ a.support ∧ i ≤ a.height then a.visits b i else ⊥

theorem padded_closed (a : Sheet E D) (b : Address κ μ) (l : p ≤ a.first) (h : Index κ) :
    ClosedTo p h (a.padded b) := by
  intro q k i _ m n
  obtain ⟨r,d,j,f⟩ := (some_at ..).mp m q le_rfl
  rw [padded] at f
  have bmem : b ∈ a.support := by
    split at f
    · exact ‹b ∈ a.support ∧ _›.1
    exact False.elim f
  have t : i ≤ a.height := by
    by_contra! bad
    obtain ⟨s,_,v,e⟩ := (some_at ..).mp (n a.height bad) q le_rfl
    rw [padded,ite_eq_right (fun g => v.property.1.not_ge g.2)] at e
    exact False.elim e
  rw [padded,ite_eq_left ⟨bmem,t⟩]
  apply a.closed b bmem q (k.trans l) i t
  · apply (some_at ..).mpr
    intro s v
    obtain ⟨z,u,o,e⟩ := (some_at ..).mp m s v
    rw [padded,ite_eq_left ⟨bmem,(show o.val < i from o.property).le.trans t⟩] at e
    exact ⟨z,u,o,e⟩
  · intro s v
    apply (some_at ..).mpr
    intro w g
    obtain ⟨z,u,o,e⟩ := (some_at ..).mp (n s v) w g
    rw [padded,ite_eq_left ⟨bmem,o.property.2.le.trans t⟩] at e
    exact ⟨z,u,o,e⟩


def extend (a : Sheet E D) (S : Set (Address κ μ)) (h : Index κ) (l : p ≤ a.first) :
    Prefix E D p S h where
  limit := a.limit
  ink := a.ink
  visits := a.padded
  bounded q d i _ j x m := (a.bounded q (d.trans l) i j x m).2
  single q d i _ := a.single q (d.trans l) i
  closed b _ i _ := a.padded_closed b l i
  mark := by
    intro b _ i _ q d m
    rw [padded] at m
    split at m
    · rename_i g
      exact a.mark b g.1 i g.2 q (d.trans l) m
    exact False.elim m

theorem extend_keeps (a : Sheet E D) (sub : a.support ⊆ S) (gt : a.height < h) (l : p ≤ a.first) :
    (a.extend S h l).Keeps a := by
  refine ⟨l,sub,gt,fun _ _ _ _ _ _ => Iff.rfl,?_⟩
  intro b m i k q _
  change (a.padded b i).atCond q ↔ _
  rw [padded,ite_eq_left ⟨m,k⟩]

end Sheet

end Continuum.Preparation.Batch.TableOrder
end
