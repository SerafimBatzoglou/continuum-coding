import SingularOrderGraph
/-! First occurrences at the singular successor. The ordinal argument is
specialized from Continuum/Segments.lean. -/
noncomputable section
namespace Singular.Orders
open Continuum Language Godel Ranks Syntax Cardinal Ordinal
open scoped Classical

def D : Bool → Type 1
  | false => V
  | true => Subsets top

def encode : (b : Bool) → D b → V
  | false => id
  | true => Subtype.val

def name (b : Bool) (x : D b) := (encode b x).val
theorem inj (b : Bool) : Function.Injective (encode b) := by
  cases b
  · exact Function.injective_id
  · exact Subtype.val_injective
theorem name_inj (b : Bool) : Function.Injective (name b) :=
  Subtype.val_injective.comp (inj b)

def Project : Bool → Z → Z → Z → Prop
  | false, _, r, z => r = z
  | true, k, r, z => (r ⊆ k ∧ r = z) ∨ (¬ r ⊆ k ∧ z = Num 0)

def Output (b : Bool) (k i z W : Z) :=
  ∃ w ∈ W, ∃ r ∈ W, Raw k i r w ∧ Project b k r z

variable {W : Type 1} {α : Type} {v : Env W α} {a c d e : W → Z}
theorem synProj (b : Bool) (k : Term v a) (r : Term v c) (z : Term v d) :
    Built v (fun w => Project b (a w) (c w) (d w)) := by
  cases b <;> simp only [Project] <;> repeat' first | apply synNum | matrixStep

theorem synOut (b : Bool) (k : Term v a) (i : Term v c) (z : Term v d) (u : Term v e) :
    Built v (fun w => Output b (a w) (c w) (d w) (e w)) := by
  unfold Output
  repeat' first | apply synRaw | apply synProj | matrixStep

def empty : Subsets top :=
  ⟨⟨∅,Singular.sub (ZFSet.empty_subset _) top.property⟩,
    (subset_iff ..).mpr (ZFSet.empty_subset _)⟩

def project : (b : Bool) → V → D b
  | false, r => r
  | true, r => if h : r.val ⊆ top.val then ⟨r,(subset_iff ..).mpr h⟩ else empty

theorem proj (b : Bool) (r : V) (z : Z) :
    Project b top.val r.val z ↔ name b (project b r) = z := by
  cases b
  · rfl
  · by_cases h : r.val ⊆ top.val
    · simp [Project,h,project,name,encode]
    · simp [Project,h,project,name,encode,empty,Num,eq_comm]

theorem retract (b : Bool) (x : D b) : project b (encode b x) = x := by
  cases b
  · rfl
  · change Subsets top at x
    simp [project,encode,(subset_iff ..).mp x.property]
    rfl

def valAt (A : V) (j : Pos) : V :=
  ⟨raw A j,Recipe.valueSmall _ _ (by rw [height]; exact
    ((site_eq big).mp (listing_mem big.le j)).2)⟩
def atPos (A : V) (b : Bool) (j : Pos) : D b := project b (valAt A j)

theorem out_iff {A : V} (h : Canonical A) (b : Bool) (i z : Z) :
    (∃ W, Output b top.val i z W) ↔ ∃ j : Pos, pt j = i ∧ name b (atPos A b j) = z := by
  constructor
  · rintro ⟨W,w,_,r,_,m,q⟩
    obtain ⟨j,rfl,rfl⟩ := (raw_iff h i r).mp ⟨w,m⟩
    exact ⟨j,rfl,(proj b (valAt A j) z).mp q⟩
  · rintro ⟨j,rfl,rfl⟩
    obtain ⟨w,m⟩ := (raw_iff h (pt j) (raw A j)).mpr ⟨j,rfl,rfl⟩
    exact ⟨{w,raw A j},w,by simp,_,by simp,m,(proj b (valAt A j) _).mpr rfl⟩

theorem at_onto {A : V} (h : Canonical A) (b : Bool) :
    Function.Surjective (atPos A b) := by
  intro x
  obtain ⟨r,l,t⟩ := h.2.2 (encode b x)
  obtain ⟨j,q⟩ := (Ranks.list_iff big.le r.val).mpr ((site_eq big).mpr
    ⟨l,by rw [← height]; exact r.property⟩)
  have e : valAt A j = encode b x := Subtype.ext (by change raw A j = _; rw [raw,q,t])
  exact ⟨j,by rw [atPos,e,retract]⟩

theorem size (b : Bool) : Nonempty (Pos ↪ D b) := by
  have l : #Pos ≤ #(Height.Idx top.val.powerset) := by
    change #μ.ord.ToType ≤ top.val.powerset.card
    rw [mk_ord_toType,ZFSet.card_powerset,top_card]
    exact Order.succ_le_iff.mpr (cantor K)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp l
  let g := f.trans (subsets top).toEmbedding
  cases b
  · exact ⟨g.trans ⟨Subtype.val,Subtype.val_injective⟩⟩
  · exact ⟨g⟩

structure Listing (X : Type 1) where
  atPos : Pos → X
  onto : Function.Surjective atPos
  large : Nonempty (Pos ↪ X)

namespace Listing
variable {X : Type 1} (L : Listing X)

noncomputable def first (x : X) :=
  (wellFounded_lt (α := Pos)).min {b | L.atPos b = x} (L.onto x)

theorem hit (x) : L.atPos (L.first x) = x :=
  (wellFounded_lt (α := Pos)).min_mem {b | L.atPos b = x} (L.onto x)

theorem first_inj : Function.Injective L.first := Function.LeftInverse.injective L.hit

theorem earliest (i) : L.first (L.atPos i) ≤ i :=
  le_of_not_gt ((wellFounded_lt (α := Pos)).not_lt_min
    {b | L.atPos b = L.atPos i} (x := i) rfl)

def before (x y : X) := L.first x < L.first y

noncomputable def intoIndex : L.before ↪r (LT.lt : Pos → _ → _) :=
  ⟨⟨_,L.first_inj⟩,Iff.rfl⟩

instance wellOrder : IsWellOrder X L.before := L.intoIndex.isWellOrder

theorem orderType : Nonempty (L.before ≃r (LT.lt : Pos → _ → _)) := by
  let r := (LT.lt : Pos → Pos → Prop)
  let s := Subrel r (· ∈ Set.range L.first)
  let e : L.before ≃r s := ⟨Equiv.ofInjective _ L.first_inj,Iff.rfl⟩
  have eq : Ordinal.type s = Ordinal.type r := by
    refine le_antisymm (Subrel.relEmbedding r _).ordinal_type_le ?_
    change typeLT μ.ord.ToType ≤ _
    rw [type_toType,ord_le,card_type]
    obtain ⟨f⟩ := L.large
    exact (mk_ord_toType _).symm.le.trans (mk_le_of_injective (e.injective.comp f.injective))
  obtain ⟨g⟩ := type_eq.mp eq
  exact ⟨e.trans g⟩


end Listing

def book {A : V} (h : Canonical A) (b : Bool) : Listing (D b) :=
  ⟨atPos A b,at_onto h b,size b⟩
end Singular.Orders
end
