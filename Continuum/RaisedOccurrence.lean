import Continuum.RaisedIdeal

/-! # First occurrences of new objects in a Boolean enumeration -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Preparation.Batch (width infinite height_le)
open Template Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : NodeAt (m+1) → Obj P → Value P}
    {x y z : Obj P} {i j : NodeAt (m+1)}


/-- Rows may repeat. Separation is required only within a row.
The witnesses to the size lower bound are names distinct on the cone. -/
structure ListAt (p : P) (D : Obj P → Value P) (G : NodeAt (m+1) → Obj P → Value P) : Prop where
  ext : ∀ i x y q, q ≤ p → (G i x).atCond q → (x =ᴮ y).atCond q → (G i y).atCond q
  single : ∀ i x y q, q ≤ p → (G i x).atCond q → (G i y).atCond q → (x =ᴮ y).atCond q
  valid : ∀ i x q, q ≤ p → (G i x).atCond q → (D x).atCond q
  supply : ∀ i, (⨆ x, G i x).atCond p
  onto : ∀ x q, q ≤ p → (D x).atCond q → (⨆ i, G i x).atCond q
  large : ∃ f : NodeAt (m+1) → Obj P, (∀ i, (D (f i)).atCond p) ∧
    ∀ i j q, q ≤ p → (f i =ᴮ f j).atCond q → i = j

namespace ListAt

def initial (G : NodeAt (m+1) → Obj P → Value P) (i : NodeAt (m+1)) (x : Obj P) :=
  ⨆ j : Set.Iio i, G j.val x

def first (G : NodeAt (m+1) → Obj P → Value P) (i : NodeAt (m+1)) (x : Obj P) :=
  G i x ⊓ (initial G i x)ᶜ

def earlier (G : NodeAt (m+1) → Obj P → Value P) (x y : Obj P) :=
  ⨆ i, initial G i x ⊓ first G i y

omit [Nonempty P] in
theorem starts (f : NodeAt (m+1) → Value P) (h : (⨆ i, f i).atCond p) :
    dense p fun q => ∃ i, (f i).atCond q ∧ ∀ j < i, (f j)ᶜ.atCond q := by
  intro q l
  let S := {i | ∃ r ≤ q, (f i).atCond r}
  have ne : S.Nonempty := by
    obtain ⟨r,k,i,b⟩ := (some_at ..).mp h q l
    exact ⟨i,r,k,b⟩
  let w := wellFounded_lt (α := NodeAt (m+1))
  obtain ⟨r,k,b⟩ := show w.min S ne ∈ S from w.min_mem S ne
  exact ⟨r,k,_,b,fun j lt s d g => w.not_lt_min S (x := j) ⟨s,d.trans k,g⟩ lt⟩

theorem initial_at :
    (initial G i x).atCond p ↔ dense p fun q => ∃ j < i, (G j x).atCond q := by
  simp only [initial,some_at,dense,Subtype.exists,Set.mem_Iio,exists_prop]

theorem first_at : (first G i x).atCond p ↔
    (G i x).atCond p ∧ ∀ j < i, (G j x)ᶜ.atCond p := by
  constructor
  · exact fun a => ⟨a.1,fun j b q l v => a.2 q l (pick_at (⟨j,b⟩ : Set.Iio i) v)⟩
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro q l v
    obtain ⟨r,k,j,c,w⟩ := initial_at.mp v q le_rfl
    exact b j c r (k.trans l) w

variable (a : ListAt p D G)
include a

theorem first_total (l : q ≤ p) (h : (D x).atCond q) : (⨆ i, first G i x).atCond q := by
  apply (some_at ..).mpr
  intro r d
  obtain ⟨s,k,i,m⟩ := starts _ (a.onto x q l h) r d
  exact ⟨s,k,i,first_at.mpr m⟩

theorem first_index (l : q ≤ p) (e : (x =ᴮ y).atCond q)
    (h : (first G i x).atCond q) (k : (first G j y).atCond q) : i = j := by
  rcases lt_trichotomy i j with b|b|b
  · exact ((first_at.mp k).2 _ b q le_rfl (a.ext _ _ _ _ l h.1 e)).elim
  · exact b
  · exact ((first_at.mp h).2 _ b q le_rfl (a.ext _ _ _ _ l k.1 (eq_flip e))).elim

omit a in
theorem initial_iff (h : (first G i x).atCond q) :
    (initial G j x).atCond q ↔ i < j := by
  constructor
  · intro t
    obtain ⟨r,d,k,b,w⟩ := initial_at.mp t q le_rfl
    exact lt_of_le_of_lt (le_of_not_gt fun g => (first_at.mp h).2 k g r d w) b
  · exact fun lt => pick_at (⟨i,lt⟩ : Set.Iio j) h.1

theorem earlier_iff (l : q ≤ p) (h : (first G i x).atCond q) (k : (first G j y).atCond q) :
    (earlier G x y).atCond q ↔ i < j := by
  constructor
  · intro v
    obtain ⟨r,d,t,b,w⟩ := (some_at ..).mp v q le_rfl
    have e := a.first_index (d.trans l) (eq_refl _ _) w (Value.down _ d k)
    subst t
    exact (initial_iff (Value.down _ d h)).mp b
  · exact fun lt => pick_at j ⟨(initial_iff h).mpr lt,k⟩

end ListAt

end Continuum.FiniteHeight.Raised
end
