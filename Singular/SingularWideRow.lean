import SingularVariableQuotient
noncomputable section
namespace Singular.Wide
open Continuum Language Godel Syntax Cardinal Ordinal Ranks LevelTree
open SingularProduct (Twin)
open SingularProduct.Moving (Tag)
open Singular.Rows (Basic synBasic Extends IsNode Common Every SomeNode Shape Complete
  synShape synComplete synTr Deck Along Meet Extra ExtraMeet synDeck synMeet
  synAlong synExtra synExtraMeet side sides valuesOf atIdx)
variable {κ : Cardinal.{0}}

structure Row (κ : Cardinal.{0}) where
  a : Cardinal.{0}
  inf : ℵ₀ ≤ a
  limit : Order.succ (Order.succ a) < κ

def width (n : Row κ) := Order.succ n.a
def ht (n : Row κ) := Order.succ (width n)
abbrev N (n : Row κ) := Continuum.Index (ht n)
abbrev Labels (n : Row κ) := Continuum.Index (width n) × Bool
abbrev H (n : Row κ) := Height.At (Order.succ (ht n))
def widthSet (n : Row κ) := (width n).ord.toZFSet
def heightSet (n : Row κ) := (ht n).ord.toZFSet
theorem htReg (n : Row κ) : RegularHeight (ht n) :=
  ⟨isRegular_succ (n.inf.trans (Order.le_succ _)),
    (n.inf.trans (Order.le_succ _)).trans_lt (Order.lt_succ _)⟩
theorem widthBound (n : Row κ) : width n ≤ ht n := Order.le_succ _
theorem labels (n : Row κ) : #(Labels n) ≤ width n := SingularProduct.Moving.tags n.inf

variable {n : Row κ} {M a b c : Z} {D : Type}
theorem memHeight (i : N n) : pt i ∈ heightSet n := pt_in i
theorem incl (l : Local κ M) (h : H n a) : a ∈ M :=
  (l.domain _).mpr (Height.mono (Order.succ_le_iff.mpr n.limit) h)

theorem gather (f : D → Z) (sz : #D ≤ ht n) (h : ∀ i, H n (f i)) :
    H n (ZFSet.range f) := by
  have inf := (htReg n).unct.le
  have c := ZFSet.lift_card_range_le (f := f)
  simp only [Cardinal.lift_id] at c
  apply (Height.at_succ inf _).mpr
  refine ZFSet.hereditarily_iff.mpr ⟨c.trans sz,?_⟩
  intro x m
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp m
  exact (Height.at_succ inf _).mp (h i)

theorem two (x : H n a) (y : H n b) : H n ({a,b} : Z) := by
  let f : Bool → Z := fun t => if t then a else b
  have e : ZFSet.range f = {a,b} := by
    ext u
    simp [ZFSet.mem_range,f,or_comm,eq_comm]
  rw [← e]
  exact gather f (mk_lt_aleph0.le.trans (htReg _).unct.le) (by rintro (_|_) <;> assumption)

theorem prSmall (x : H n a) (y : H n b) : H n (pr a b) :=
  two (by simpa using two x x) (two x y)
theorem trSmall (x : H n a) (y : H n b) (z : H n c) : H n (tr a b c) :=
  prSmall (prSmall x y) z

theorem heightSmall (n : Row κ) : H n (heightSet n) :=
  smallOrd (htReg n).unct.le (ZFSet.isOrdinal_toZFSet _) ((card_toZFSet _).trans (card_ord _)).le
theorem widthSmall (n : Row κ) : H n (widthSet n) :=
  Height.down (heightSmall n) (toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr (Order.lt_succ _)))
theorem ptSmall (x : N n) : H n (pt x) :=
  Height.down (heightSmall _) (memHeight _)
theorem numSmall (n : Row κ) (k : ℕ) : H n (Num k) := by
  rw [Num,← pt_nat (htReg n).unct.le]
  exact ptSmall _
def label (i : Labels n) := pr (pt i.1) (side i.2)
theorem labelSmall (i : Labels n) : H n (label i) :=
  prSmall (Height.down (widthSmall n) (pt_in i.1)) (numSmall _ _)
theorem labelsInj : Function.Injective (label (n := n)) := by
  intro i j h
  obtain ⟨a,b⟩ := ZFSet.pair_inj.mp h
  exact Prod.ext (pt_inj a) (sides b)

def Label (M t i : Z) :=
  ∃ p ∈ t, ∃ b ∈ M, (b = Num 0 ∨ b = Num 1) ∧ i = pr p b

theorem label_iff (l : Local κ M) (i : Z) :
    Label M (widthSet n) i ↔ ∃ j : Labels n, label j = i := by
  constructor
  · rintro ⟨p,e,b,_,a,rfl⟩
    obtain ⟨j,rfl⟩ := pt_onto (μ := width n) e
    rcases a with rfl|rfl
    · exact ⟨(j,false),rfl⟩
    · exact ⟨(j,true),rfl⟩
  · rintro ⟨⟨x,b⟩,rfl⟩
    exact ⟨_,pt_in x,_,incl l (numSmall n b.toNat),by cases b <;> simp,rfl⟩

theorem allPt {P : Z → Prop} :
    (∀ x ∈ heightSet n, P x) ↔ ∀ j : N n, P (pt j) := by
  refine ⟨fun h j => h _ (memHeight j),fun h x m => ?_⟩
  obtain ⟨j,rfl⟩ := pt_onto (μ := ht n) m
  exact h _
theorem exPt {P : Z → Prop} :
    (∃ x ∈ heightSet n, P x) ↔ ∃ j : N n, P (pt j) := by
  refine ⟨?_,fun ⟨j,t⟩ => ⟨_,memHeight j,t⟩⟩
  rintro ⟨x,m,h⟩
  obtain ⟨j,rfl⟩ := pt_onto (μ := ht n) m
  exact ⟨j,h⟩


end Singular.Wide
end
