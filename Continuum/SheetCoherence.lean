import Continuum.BoardRecords

/-! # Comparable active labels and local end extension -/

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

def Under (p : P) (a c : Sheet E D) :=
  ∀ q ≤ p, ∀ l : q ≤ a.first, q ≤ c.first → a.move q l ≤ c

theorem Under.down (u : Under p a c) (l : q ≤ p) : Under q a c :=
  fun r m => u r (m.trans l)

theorem under_of_le (l : a ≤ c) : Under p a c :=
  fun q _ k _ => (a.move_le q k).trans l

theorem move_mono (k : q ≤ a.first) (l : q ≤ c.first)
    (e : a.move q k ≤ c) : a.move q k ≤ c.move q l :=
  ⟨le_rfl,e.supp,e.height,e.rows,e.ends⟩

theorem Under.trans (v : Under p a c) (u : Under p c d)
    (l : p ≤ c.first) : Under p a d := by
  intro q k m n
  exact (move_mono m (k.trans l) (v q k m (k.trans l))).trans
    (u q k (k.trans l) n)

/-- Heights order the labels whose first coordinates can be active together. -/
def Coherent (U : Set (Sheet E D)) :=
  ∀ a ∈ U, ∀ c ∈ U, a.height ≤ c.height → ∀ q ≤ a.first, ∀ l : q ≤ c.first,
    c.move q l ≤ a

structure LimitAt (U : Set (Sheet E D)) (p : P) (h : Index κ) : Prop where
  coh : Coherent U
  low : ∀ a ∈ U, a.height < h
  app : ∀ q ≤ p, ∀ i < h, ∃ r ≤ q, ∃ a ∈ U, r ≤ a.first ∧ i < a.height

theorem LimitAt.later (u : LimitAt U p h) (l : q ≤ p) (m : a ∈ U) (n : q ≤ a.first)
    (t : i < h) :
    ∃ r ≤ q, ∃ c ∈ U, ∃ k : r ≤ c.first, i < c.height ∧ c.move r k ≤ a := by
  obtain ⟨r,d,c,f,k,g⟩ := u.app q l _ (max_lt t (u.low a m))
  exact ⟨r,d,c,f,k,(le_max_left _ _).trans_lt g,
    u.coh a m c f ((le_max_right _ _).trans g.le) r (d.trans n) k⟩

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
