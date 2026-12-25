import Continuum.BoardRecords
import Continuum.KnasterProjection

/-! # Amalgamating compatible named rows over an arbitrary common first coordinate -/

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


open scoped Classical

def Matches (a c : Sheet E D) (p : P) :=
  a.height = c.height ∧
  (∀ i ≤ a.height, ∀ j x, Same p (a.ink i j x) (c.ink i j x)) ∧
  ∀ b ∈ a.support ∩ c.support, ∀ i ≤ a.height, Same p (a.visits b i) (c.visits b i)

def merge (l : p ≤ a.first) (k : p ≤ c.first) (m : a.Matches c p)
    (h : Index κ) : Prefix E D p (a.support ∪ c.support) h where
  limit := a.limit
  ink := a.ink
  visits b := if b ∈ a.support then a.padded b else c.padded b
  bounded q d i _ j x v := (a.bounded q (d.trans l) i j x v).2
  single q d i _ := a.single q (d.trans l) i
  closed := by
    intro b _ i _
    split
    · exact a.padded_closed b l i
    exact c.padded_closed b k i
  mark := by
    intro b _ i _ q d v j x f g
    split at v
    · rw [padded] at v
      split at v
      · rename_i t
        exact a.mark b t.1 i t.2 q (d.trans l) v j x f g
      exact False.elim v
    rw [padded] at v
    split at v
    · rename_i t
      exact (m.2.1 i (t.2.trans m.1.ge) j x q d).mpr
        (c.mark b t.1 i t.2 q (d.trans k) v j x f g)
    exact False.elim v

theorem merge_keeps (l : p ≤ a.first) (k : p ≤ c.first) (m : a.Matches c p)
    (t : a.height < h) : (merge l k m h).Keeps a ∧ (merge l k m h).Keeps c := by
  constructor
  · refine ⟨l,subset_union_left,t,fun _ _ _ _ _ _ => Iff.rfl,?_⟩
    intro b u i v q _
    simp only [merge,ite_eq_left u,padded,ite_eq_left (And.intro u v)]
  refine ⟨k,subset_union_right,m.1.ge.trans_lt t,
    fun i v => m.2.1 i (v.trans m.1.ge),?_⟩
  intro b u i v q d
  have w := v.trans m.1.ge
  by_cases f : b ∈ a.support
  · simp only [merge,ite_eq_left f,padded,ite_eq_left (And.intro f w)]
    exact m.2.2 b ⟨f,u⟩ i w q d
  simp only [merge,ite_eq_right f,padded,ite_eq_left (And.intro u v)]

theorem join (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b))
    (eq : ∀ p ≤ a.first, p ≤ c.first → a.Matches c p) :
    (prior E D).JoinOver a c := by
  intro p l k
  have sz := (mk_union_le a.support c.support).trans_lt
    (add_lt_of_lt reg.unct.le a.small c.small)
  obtain ⟨q,d,h,t,sep,j,v⟩ := new_row (D := D) reg cp bij sz p a.height
  obtain ⟨u,w⟩ := merge_keeps l k (eq p l k) t
  exact ⟨_,Prefix.finish_le _ _ u bij sz d sep j v,Prefix.finish_le _ _ w bij sz d sep j v,d⟩

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
