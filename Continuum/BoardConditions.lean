import Continuum.TablePersistence

/-! # Partial named tables on a cone of the previous forcing -/

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


def ClosedTo (p : P) (h : Index κ) (V : Name κ P) :=
  ∀ q ≤ p, ∀ i ≤ h, (⨆ j : Iio i, V j.val).atCond q →
    (∀ j < i, (⨆ k : Ioo j i, V k.val).atCond q) → (V i).atCond q

/-- The support, height and a strict bound on columns are fixed.
The entries and the closed sets are names in the preceding order. -/
structure Sheet (E : Books κ μ P) (D : Address κ μ → Value P) where
  first : P
  support : Set (Address κ μ)
  small : #support < κ
  height : Index κ
  limit : Index κ
  ink : Board κ P
  visits : Address κ μ → Name κ P
  bounded : ∀ q ≤ first, ∀ i j x, (ink i j x).atCond q → i ≤ height ∧ j < limit
  single : ∀ q ≤ first, ∀ i j x y, (ink i j x).atCond q → (ink i j y).atCond q → x = y
  closed : ∀ b ∈ support, ClosedTo first height (visits b)
  top : ∀ b ∈ support, (visits b height).atCond first
  mark : ∀ b ∈ support, ∀ i ≤ height, ∀ q ≤ first, (visits b i).atCond q →
    ∀ j x, (column (E b) i j).atCond q → (lit (D b) x).atCond q → (ink i j x).atCond q
  sep : SeparatedAt E support height first

namespace Sheet

structure Ext (a b : Sheet E D) : Prop where
  first : a.first ≤ b.first
  supp : b.support ⊆ a.support
  height : b.height ≤ a.height
  rows : ∀ i ≤ b.height, ∀ j x, Same a.first (a.ink i j x) (b.ink i j x)
  ends : ∀ z ∈ b.support, ∀ i ≤ b.height, Same a.first (a.visits z i) (b.visits z i)

instance : Preorder (Sheet E D) where
  le := Ext
  le_refl _ := ⟨le_rfl,Subset.rfl,le_rfl,fun _ _ _ _ _ _ => Iff.rfl,fun _ _ _ _ _ _ => Iff.rfl⟩
  le_trans _ _ _ a b :=
    ⟨a.first.trans b.first,b.supp.trans a.supp,b.height.trans a.height,
      fun i l j x q d => (a.rows i (l.trans b.height) j x q d).trans
        (b.rows i l j x q (d.trans a.first)),
      fun z m i l q d => (a.ends z (b.supp m) i (l.trans b.height) q d).trans
        (b.ends z m i l q (d.trans a.first))⟩

def blank (E : Books κ μ P) (D : Address κ μ → Value P) (reg : RegularHeight κ) (p : P)
    (o : Index κ) : Sheet E D where
  first := p
  support := ∅
  small := mk_lt_aleph0.trans reg.unct
  height := o
  limit := o
  ink _ _ _ := ⊥
  visits _ _ := ⊥
  bounded _ _ _ _ _ a := False.elim a
  single _ _ _ _ _ _ a := False.elim a
  closed _ m := False.elim m
  top _ m := False.elim m
  mark _ m := False.elim m
  sep _ m := False.elim m


theorem nonempty (reg : RegularHeight κ) : Nonempty (Sheet E D) := by
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  exact ⟨blank _ _ reg (Classical.choice inferInstance) o⟩

def move (a : Sheet E D) (p : P) (l : p ≤ a.first) : Sheet E D where
  first := p
  support := a.support
  small := a.small
  height := a.height
  limit := a.limit
  ink := a.ink
  visits := a.visits
  bounded _ k := a.bounded _ (k.trans l)
  single _ k := a.single _ (k.trans l)
  closed b m _ k := a.closed b m _ (k.trans l)
  top b m := Value.down _ l (a.top b m)
  mark b m i d _ k := a.mark b m i d _ (k.trans l)
  sep b m c n t := ⟨Value.down _ l (a.sep b m c n t).1,
    fun i q k => (a.sep b m c n t).2 i q (k.trans l)⟩

theorem move_le (a : Sheet E D) (p : P) (l : p ≤ a.first) : a.move p l ≤ a :=
  ⟨l,Subset.rfl,le_rfl,fun _ _ _ _ _ _ => Iff.rfl,fun _ _ _ _ _ _ => Iff.rfl⟩

def prior (E : Books κ μ P) (D : Address κ μ → Value P) : Projection (Sheet E D) P where
  proj := first
  mono _ _ h := h.first
  lift a p l := ⟨a.move p l,a.move_le p l,le_rfl⟩

theorem onto (reg : RegularHeight κ) : Function.Surjective (prior E D).proj := by
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  exact fun p => ⟨blank E D reg p o,rfl⟩

end Sheet

end Continuum.Preparation.Batch.TableOrder
end
