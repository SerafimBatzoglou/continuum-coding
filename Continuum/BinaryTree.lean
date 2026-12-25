module

public import Continuum.TreeProduct

/-! # Binary approximations for the independent trees of §8

A node records the positions of the ones strictly below its height.
An approximation is determined by its top level. All lower levels consist
of restrictions. This gives unique predecessors, distinct limit paths,
and normality without a separate system of labels.
-/

@[expose] public section
noncomputable section
namespace Continuum.Sealing
open Cardinal Set

variable {ρ θ : Cardinal.{0}}

structure Stem (ρ : Cardinal.{0}) where
  ht : Index ρ
  bits : Set (Index ρ)
  bd : bits ⊆ Iio ht

namespace Stem

def cut (x : Set (Index ρ)) (i : Index ρ) : Stem ρ :=
  ⟨i,x ∩ Iio i,inter_subset_right⟩

def Fits (x : Set (Index ρ)) (s : Stem ρ) : Prop := x ∩ Iio s.ht = s.bits

theorem ext {a b : Stem ρ} (h : a.ht = b.ht) (k : a.bits = b.bits) : a = b := by
  cases a
  cases b
  congr

variable {x y : Set (Index ρ)} {s t v : Stem ρ} {i j : Index ρ}

theorem fits_cut (x : Set (Index ρ)) (i) : Fits x (cut x i) := rfl
theorem self (s : Stem ρ) : Fits s.bits s := inter_eq_self_of_subset_left s.bd

theorem Fits.eq (h : Fits x s) : cut x s.ht = s := ext rfl h

theorem Fits.sub (h : Fits x s) : s.bits ⊆ x := by
  rw [← show x ∩ Iio s.ht = s.bits from h]
  exact inter_subset_left

theorem Fits.lower (a : Fits x s) (b : Fits y (cut x j)) (l : s.ht ≤ j) :
    Fits y s := by
  have eq : y ∩ Iio j = x ∩ Iio j := b
  have sub : Iio s.ht ⊆ Iio j := Iio_subset_Iio l
  change y ∩ Iio s.ht = _
  rw [← inter_eq_self_of_subset_right sub,← inter_assoc,eq,inter_assoc,
    inter_eq_self_of_subset_right sub]
  exact a

theorem Fits.trans (h : Fits x t) (a : Fits t.bits s) (l : s.ht ≤ t.ht) :
    Fits x s := by
  apply a.lower (j := t.ht) _ l
  exact (show x ∩ Iio t.ht = t.bits from h).trans (self t).symm

instance : PartialOrder (Stem ρ) where
  le s t := t.ht ≤ s.ht ∧ Fits s.bits t
  le_refl s := ⟨le_rfl,self s⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1,h.2.trans k.2 k.1⟩
  le_antisymm _ _ h k := ext (le_antisymm k.1 h.1) (Subset.antisymm k.2.sub h.2.sub)

theorem Fits.down (a : Fits x s) (l : s ≤ t) : Fits x t := a.trans l.2 l.1

theorem Fits.compare (a : Fits x s) (b : Fits x t) (h : s.ht ≤ t.ht) : t ≤ s := by
  refine ⟨h,?_⟩
  have eq : t.bits = x ∩ Iio t.ht := b.symm
  change t.bits ∩ Iio s.ht = _
  rw [eq,inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio h)]
  exact a

theorem cut_le (x : Set (Index ρ)) (h : i ≤ j) : cut x j ≤ cut x i :=
  (fits_cut x i).compare (fits_cut x j) h

theorem Fits.above (a : Fits x s) (l : s.ht ≤ i) : cut x i ≤ s :=
  a.compare (fits_cut x i) l

theorem same (h : Compatible s t) (eq : s.ht = t.ht) : s = t := by
  obtain ⟨v,a,b⟩ := h
  exact le_antisymm (b.2.compare a.2 eq.ge) (a.2.compare b.2 eq.le)

end Stem
open Stem

def Chain (s : Set (Stem ρ)) :=
  ∀ a ∈ s, ∀ b ∈ s, a.ht ≤ b.ht → b ≤ a

def unionPath (s : Set (Stem ρ)) := ⋃ a : s, a.val.bits

theorem Chain.through {s : Set (Stem ρ)} (h : Chain s) {a} (ha : a ∈ s) :
    Fits (unionPath s) a := by
  apply Subset.antisymm
  · rintro i ⟨m,l⟩
    obtain ⟨b,hb⟩ := mem_iUnion.mp m
    rcases le_total b.val.ht a.ht with e|e
    · exact (h _ b.property _ ha e).2.sub hb
    · exact (show b.val.bits ∩ Iio a.ht = a.bits from
        (h _ ha _ b.property e).2) ▸ (show i ∈ b.val.bits ∩ Iio a.ht from ⟨hb,l⟩)
  · exact fun i hi => ⟨mem_iUnion.mpr ⟨⟨a,ha⟩,hi⟩,a.bd hi⟩

theorem chain_of_fits {s : Set (Stem ρ)} {x} (h : ∀ a ∈ s, Fits x a) : Chain s :=
  fun _ ha _ hb l => (h _ ha).compare (h _ hb) l

def Below (h : Index ρ) (z : Set (Set (Index ρ))) (s : Stem ρ) : Prop :=
  s.ht ≤ h ∧ ∃ x ∈ z, Fits x s

/-- Short chains have a common extension at the top, which also
supplies their node at the supremum by restriction. -/
structure Approx (θ ρ : Cardinal.{0}) where
  height : Index ρ
  top : Set (Set (Index ρ))
  bounded : ∀ x ∈ top, x ⊆ Iio height
  size : #top ≤ θ
  inhabited : top.Nonempty
  split : ∀ x ∈ top, ∀ i < height, ∃ y ∈ top, Fits y (cut x i) ∧ (i ∈ y ↔ i ∉ x)
  closed : ∀ s : Set (Stem ρ), #s < θ → Chain s →
    (∀ a ∈ s, Below height top a) → ∃ x ∈ top, ∀ a ∈ s, Fits x a

namespace Approx

def body (a : Approx θ ρ) := {s | Below a.height a.top s}

variable {a b : Approx θ ρ} {s t : Stem ρ}

theorem downward (m : s ∈ a.body) (l : s ≤ t) : t ∈ a.body := by
  obtain ⟨h,x,hx,f⟩ := m
  exact ⟨l.1.trans h,x,hx,f.down l⟩

theorem project {x} (hx : x ∈ a.top) {i} (l : i ≤ a.height) :
    cut x i ∈ a.body := ⟨l,x,hx,rfl⟩

theorem extend (m : s ∈ a.body) {i} (h : s.ht ≤ i) (l : i ≤ a.height) :
    ∃ t ∈ a.body, t.ht = i ∧ t ≤ s := by
  obtain ⟨_,x,hx,f⟩ := m
  exact ⟨_,project hx l,rfl,f.above h⟩

instance : Preorder (Approx θ ρ) where
  le b a := a.height ≤ b.height ∧ ∀ s : Stem ρ, s.ht ≤ a.height → (s ∈ b.body ↔ s ∈ a.body)
  le_refl _ := ⟨le_rfl,fun _ _ => Iff.rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1,fun _ l => (h.2 _ (l.trans k.1)).trans (k.2 _ l)⟩

theorem keeps (l : b ≤ a) (m : s ∈ a.body) : s ∈ b.body := (l.2 _ m.1).mpr m

theorem le_of_top (l : a.height ≤ b.height)
    (old : ∀ x ∈ a.top, ∃ y ∈ b.top, Fits y (cut x a.height))
    (back : ∀ y ∈ b.top, ∃ x ∈ a.top, Fits x (cut y a.height)) : b ≤ a := by
  refine ⟨l,?_⟩
  intro s hs
  constructor
  · rintro ⟨_,y,hy,h⟩
    obtain ⟨x,hx,f⟩ := back y hy
    exact ⟨hs,x,hx,h.lower f hs⟩
  · rintro ⟨_,x,hx,h⟩
    obtain ⟨y,hy,f⟩ := old x hx
    exact ⟨hs.trans l,y,hy,h.lower f hs⟩

end Approx
end Continuum.Sealing
end
