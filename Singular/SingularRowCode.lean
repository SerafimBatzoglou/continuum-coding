import SingularFinalQuery
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read
open FiniteHeight (base)
variable {n : ℕ} {M a b c : Z} {D : Type}

abbrev H (n : ℕ) := Height.At (Order.succ (ht n))
def widthSet (n : ℕ) := cardAt (2*n+1)
def heightSet (n : ℕ) := cardAt (2*n+2)

theorem limit (n : ℕ) : Order.succ (ht n) ≤ K :=
  Order.succ_le_iff.mpr (aleph_lt_aleph.mpr (natCast_lt_omega0 _))
theorem incl (l : Local K M) (h : H n a) : a ∈ M :=
  (l.domain _).mpr (Height.mono (limit _) h)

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

theorem heightSmall (n : ℕ) : H n (heightSet n) :=
  smallOrd (htReg n).unct.le (ZFSet.isOrdinal_toZFSet _) (htEq _).le
theorem widthSmall (n : ℕ) : H n (widthSet n) :=
  Height.down (heightSmall n) (heights.mpr (Nat.lt_succ_self _))
theorem ptSmall (x : N n) : H n (pt x) :=
  Height.down (heightSmall _) (memHeight _)
theorem numSmall (n k : ℕ) : H n (Num k) := by
  rw [Num,← pt_nat (htReg n).unct.le]
  exact ptSmall _
theorem placeSmall (i : Places n) : H n (pt i.val) := by
  have lt : Continuum.Index.rank i.val < (width n).ord := by
    obtain ⟨x,hx⟩ := i
    change Continuum.Index.rank x < (width n).ord
    rw [← hx]
    exact Nat.find_spec (reaches x)
  exact Height.down (widthSmall _) (toZFSet_mem_toZFSet_iff.mpr lt)

def side (b : Bool) := Num b.toNat
def label (i : Labels n) := pr (pt i.1.val) (side i.2)
theorem labelSmall (i : Labels n) : H n (label i) :=
  prSmall (placeSmall i.1) (numSmall _ _)
theorem sides : Function.Injective side := by
  intro x y h
  exact (show Function.Injective Bool.toNat from by decide)
    (Nat.cast_injective (R := Ordinal.{0}) (toZFSet_injective h))
theorem labelsInj : Function.Injective (label (n := n)) := by
  intro i j h
  obtain ⟨a,b⟩ := ZFSet.pair_inj.mp h
  exact Prod.ext (Subtype.ext (pt_inj a)) (sides b)

def Label (M t i : Z) :=
  ∃ p ∈ t, Place M t p ∧ ∃ b ∈ M, (b = Num 0 ∨ b = Num 1) ∧ i = pr p b

theorem label_iff (l : Local K M) (i : Z) :
    Label M (widthSet n) i ↔ ∃ j : Labels n, label j = i := by
  constructor
  · rintro ⟨p,e,h,b,_,a,rfl⟩
    have m := (ZFSet.isOrdinal_toZFSet _).mem_trans e
      ((l.ord (ZFSet.isOrdinal_toZFSet _)).mp (localCard l (2*n+1)))
    obtain ⟨x,rfl⟩ := pt_onto m
    have d := (place_iff l _).mp h
    have eq := toZFSet_injective d
    have k := Cardinal.ord_injective eq
    have r : 2*n+1 = 2*rowOf x+1 := (show StrictMono base from
      fun _ _ h => FiniteHeight.strict h).injective k
    let j : Places n := ⟨x,by omega⟩
    rcases a with rfl|rfl
    · exact ⟨(j,false),rfl⟩
    · exact ⟨(j,true),rfl⟩
  · rintro ⟨⟨x,b⟩,rfl⟩
    have h := (place_iff (t := widthSet n) l x.val).mpr (rowpoint x).symm
    exact ⟨_,h.2.1,h,_,localNum l b.toNat,by cases b <;> simp,rfl⟩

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

end Singular.Rows
end
