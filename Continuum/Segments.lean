module

public import Continuum.Enumeration

/-!
# First occurrences in a possibly redundant enumeration

The domain may live one universe above its index set, as H does.
Every range over a proper prefix is a proper segment. The endpoint need
not be the object enumerated immediately after the prefix.
-/

@[expose] public section
namespace Continuum.FiniteHeight
open Cardinal Ordinal

universe u
variable {m : ℕ} {X : Type u}

structure Listing (m : ℕ) (X : Type u) where
  atPos : Index m → X
  onto : Function.Surjective atPos
  large : Nonempty (Index m ↪ X)

namespace Listing
variable (L : Listing m X)

noncomputable def first (x : X) :=
  (wellFounded_lt (α := Index m)).min {b | L.atPos b = x} (L.onto x)

theorem hit (x) : L.atPos (L.first x) = x :=
  (wellFounded_lt (α := Index m)).min_mem {b | L.atPos b = x} (L.onto x)

theorem first_inj : Function.Injective L.first := Function.LeftInverse.injective L.hit

theorem earliest (i) : L.first (L.atPos i) ≤ i :=
  le_of_not_gt ((wellFounded_lt (α := Index m)).not_lt_min
    {b | L.atPos b = L.atPos i} (x := i) rfl)

def before (x y : X) := L.first x < L.first y

noncomputable def intoIndex : L.before ↪r (LT.lt : Index m → _ → _) :=
  ⟨⟨_,L.first_inj⟩,Iff.rfl⟩

instance wellOrder : IsWellOrder X L.before := L.intoIndex.isWellOrder

theorem orderType : Nonempty (L.before ≃r (LT.lt : Index m → _ → _)) := by
  let r := (LT.lt : Index m → Index m → Prop)
  let s := Subrel r (· ∈ Set.range L.first)
  let e : L.before ≃r s := ⟨Equiv.ofInjective _ L.first_inj,Iff.rfl⟩
  have eq : Ordinal.type s = Ordinal.type r := by
    refine le_antisymm (Subrel.relEmbedding r _).ordinal_type_le ?_
    change typeLT (base (m+1)).ord.ToType ≤ _
    rw [type_toType,ord_le,card_type]
    obtain ⟨f⟩ := L.large
    exact (mk_ord_toType _).symm.le.trans (mk_le_of_injective (e.injective.comp f.injective))
  obtain ⟨g⟩ := type_eq.mp eq
  exact ⟨e.trans g⟩

def initial (i : Index m) : Set X := {x | ∃ j, j < i ∧ L.atPos j = x}

theorem mem_initial (i : Index m) (x : X) :
    x ∈ L.initial i ↔ L.first x < i := by
  constructor
  · rintro ⟨j,lt,rfl⟩
    exact lt_of_le_of_lt (L.earliest j) lt
  · intro h
    exact ⟨_,h,L.hit x⟩

theorem missing (i : Index m) : ∃ x, x ∉ L.initial i := by
  by_contra! all
  obtain ⟨f⟩ := L.large
  let g := fun b => (⟨L.first (f b),(L.mem_initial _ _).mp (all (f b))⟩ :
    {j : Index m // j < i})
  have small : #({j : Index m // j < i}) < base (m+1) := by
    rw [← card_typein (r := (LT.lt : Index m → _ → _))]
    exact lt_ord.mp (typein_lt_self i)
  have h : Function.Injective g :=
    fun _ _ e => f.injective (L.first_inj (congrArg Subtype.val e))
  exact small.not_ge ((mk_ord_toType _).symm.le.trans (mk_le_of_injective h))

theorem proper (i : Index m) : ∃ y, L.initial i = {x | L.before x y} := by
  obtain ⟨y,miss,min⟩ := (IsWellOrder.wf (r := L.before)).has_min
    {x | x ∉ L.initial i} (L.missing i)
  refine ⟨y,Set.ext fun x => ?_⟩
  constructor
  · intro h
    exact lt_of_lt_of_le ((L.mem_initial _ _).mp h)
      (le_of_not_gt (mt (L.mem_initial _ _).mpr miss))
  · intro h
    exact by_contra fun outside => min x outside h

def segments : Set (Set X) := {A | ∃ y, A = {x | L.before x y}}

theorem range_eq : L.segments = Set.range L.initial := by
  ext A
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨L.first y,Set.ext fun x => L.mem_initial _ _⟩
  · rintro ⟨i,rfl⟩
    exact L.proper i

theorem by_segment (x y : X) :
    L.before x y ↔ ∃ A ∈ L.segments, x ∈ A ∧ y ∉ A := by
  constructor
  · intro h
    exact ⟨_,⟨y,rfl⟩,h,lt_irrefl (L.first y)⟩
  · rintro ⟨_,⟨z,rfl⟩,h,ne⟩
    exact lt_of_lt_of_le h (le_of_not_gt ne)

end Listing

open Template
noncomputable def Template.Enumeration.listing {F : Language.Matrix (Params m)}
    (e : Enumeration F) : Listing m (Set (Points m)) where
  atPos := e.values
  onto := e.onto
  large := (Cardinal.le_def _ _).mp (by
    rw [mk_ord_toType,mk_set,mk_ord_toType,← succ,Order.succ_le_iff]
    exact Cardinal.cantor _)

end Continuum.FiniteHeight
