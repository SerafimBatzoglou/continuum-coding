import Continuum.SheetCoherence

/-! # Separation at a limit of heights for precisely the active addresses -/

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

def active (U : Set (Sheet E D)) (b : Address κ μ) :=
  Value.close fun q => ∃ a ∈ U, q ≤ a.first ∧ b ∈ a.support

theorem LimitAt.both (u : LimitAt U p h) {b' : Address κ μ}
    (l : q ≤ p) (m : (active U b).atCond q) (n : (active U b').atCond q)
    (t : i < h) :
    ∃ r ≤ q, ∃ a ∈ U, r ≤ a.first ∧ b ∈ a.support ∧ b' ∈ a.support ∧ i < a.height := by
  obtain ⟨v,k,a,f,g,w⟩ := m q le_rfl
  obtain ⟨z,y,c,s,o,e⟩ := n v k
  have zq := y.trans k
  obtain ⟨r,d,a',f',g',t',j⟩ := u.later (zq.trans l) f (y.trans g) (max_lt t (u.low c s))
  have j' := u.coh c s a' f' ((le_max_right _ _).trans t'.le) _ (d.trans o) g'
  exact ⟨r,d.trans zq,a',f',g',j.supp w,j'.supp e,(le_max_left _ _).trans_lt t'⟩

theorem LimitAt.separate (u : LimitAt U p h) (l : q ≤ p)
    (start : ∃ i, i < h) : SeparatedAt E {b | (active U b).atCond q} h q := by
  obtain ⟨i,t⟩ := start
  intro b m c n lt
  constructor
  · apply (some_at ..).mpr
    intro v k
    obtain ⟨r,d,a,f,g,w,e,_⟩ := u.both (k.trans l) (Value.down _ k m) (Value.down _ k n) t
    obtain ⟨z,y,j,b'⟩ := (some_at ..).mp (a.sep b w c e lt).1 r g
    exact ⟨z,y.trans d,⟨j.val,lt_trans j.property (u.low a f)⟩,b'⟩
  intro x v k inb
  apply (some_at ..).mpr
  intro z d
  obtain ⟨r,g,j,w⟩ := (some_at ..).mp inb z d
  have rq := g.trans (d.trans k)
  obtain ⟨s,y,a,f,o,e,e',t'⟩ := u.both (rq.trans l) (Value.down _ rq m)
    (Value.down _ rq n) (show j.val < h from j.property)
  have inc := (a.sep b e c e' lt).2 x s o
    (pick_at (⟨j.val,t'⟩ : Iio a.height) (Value.down _ y w))
  obtain ⟨v',k',j',m'⟩ := (some_at ..).mp inc s le_rfl
  exact ⟨v',k'.trans (y.trans g),⟨j'.val,lt_trans j'.property (u.low a f)⟩,m'⟩



def finalRow (U : Set (Sheet E D)) (h j : Index κ) (x : Bool) :=
  ⨆ b, active U b ⊓ (column (E b) h j ⊓ lit (D b) x)

theorem LimitAt.unique (u : LimitAt U p h) (bij : ∀ b q, BijAt q (E b))
    (start : ∃ i, i < h) (l : q ≤ p)
    (m : (finalRow U h j x).atCond q) (n : (finalRow U h j y).atCond q) : x = y := by
  obtain ⟨v,k,b,w,o,e⟩ := (some_at ..).mp m q le_rfl
  obtain ⟨r,d,c,g,f,t⟩ := (some_at ..).mp n v k
  have sep := u.separate (d.trans (k.trans l)) start
  exact assignment_single bij sep
    (TableOrder.mark (D := D) (b := b) (Value.down _ d w) (Value.down _ d o) (Value.down _ d e))
    (TableOrder.mark (D := D) (b := c) g f t)

abbrev supports (U : Set (Sheet E D)) := ⋃ a : U, a.val.support

theorem row_bound (m : (finalRow U h j x).atCond q) :
    (assignment E D (supports U) h j x).atCond q := by
  apply Value.regular
  intro r l
  obtain ⟨s,k,b,w,o,e⟩ := (some_at ..).mp m r l
  obtain ⟨v,d,a,f,_,g⟩ := w s le_rfl
  have mem : b ∈ supports U := mem_iUnion.mpr ⟨⟨a,f⟩,g⟩
  exact ⟨v,d.trans k,TableOrder.mark mem (Value.down _ d o) (Value.down _ d e)⟩

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
