import Continuum.SheetLimitColumns

/-! # Combining compatible partial tables below the limit height -/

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


variable {U : Set (Sheet E D)} {d : Sheet E D}

def inkAt (U : Set (Sheet E D)) (h : Index κ) : Board κ P :=
  fun i j x => if i < h then Value.close fun q => ∃ a ∈ U,
    q ≤ a.first ∧ (a.ink i j x).atCond q
  else if i = h then finalRow U h j x else ⊥

def visitAt (U : Set (Sheet E D)) (h : Index κ) (b : Address κ μ) : Name κ P :=
  fun i => if i < h then Value.close fun q => ∃ a ∈ U,
    q ≤ a.first ∧ b ∈ a.support ∧ i ≤ a.height ∧ (a.visits b i).atCond q
  else if i = h then active U b else ⊥

theorem LimitAt.ink (u : LimitAt U p h) (m : a ∈ U) (l : q ≤ a.first)
    (t : i ≤ a.height) :
    (inkAt U h i j x).atCond q ↔ (a.ink i j x).atCond q := by
  rw [inkAt,ite_eq_left (t.trans_lt (u.low a m))]
  constructor
  · intro g
    apply Value.regular
    intro r d
    obtain ⟨s,e,c,f,k,v⟩ := g r d
    have sa := e.trans (d.trans l)
    refine ⟨s,e,?_⟩
    rcases le_total a.height c.height with ht|ht
    · exact ((u.coh a m c f ht s sa k).rows i t j x s le_rfl).mp v
    · have b := (c.bounded s k i j x v).1
      exact ((u.coh c f a m ht s k sa).rows i b j x s le_rfl).mpr v
  · intro g r d
    exact ⟨r,le_rfl,a,m,d.trans l,Value.down _ d g⟩

theorem LimitAt.visit (u : LimitAt U p h) (m : a ∈ U) (l : q ≤ a.first)
    (w : b ∈ a.support) (t : i ≤ a.height) :
    (visitAt U h b i).atCond q ↔ (a.visits b i).atCond q := by
  rw [visitAt,ite_eq_left (t.trans_lt (u.low a m))]
  constructor
  · intro g
    apply Value.regular
    intro r d
    obtain ⟨s,e,c,f,k,z,y,v⟩ := g r d
    have sa := e.trans (d.trans l)
    refine ⟨s,e,?_⟩
    rcases le_total a.height c.height with ht|ht
    · exact ((u.coh a m c f ht s sa k).ends b w i t s le_rfl).mp v
    · exact ((u.coh c f a m ht s k sa).ends b z i y s le_rfl).mpr v
  · intro g r d
    exact ⟨r,le_rfl,a,m,d.trans l,w,t,Value.down _ d g⟩

theorem LimitAt.single (u : LimitAt U p h) (bij : ∀ b q, BijAt q (E b))
    (start : ∃ i, i < h) (l : q ≤ p)
    (m : (inkAt U h i j x).atCond q) (n : (inkAt U h i j y).atCond q) : x = y := by
  by_cases t : i < h
  · obtain ⟨r,d,a,f,g,v⟩ := u.app q l i t
    exact a.single r g i j x y ((u.ink f g v.le).mp (Value.down _ d m))
      ((u.ink f g v.le).mp (Value.down _ d n))
  rw [inkAt,ite_eq_right t] at m n
  split at m
  · rename_i e
    rw [ite_eq_left e] at n
    exact u.unique bij start l m n
  exact False.elim m

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
