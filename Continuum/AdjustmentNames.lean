import Continuum.CurrentAdjustment

/-! # Arbitrary names for the current partial-function conditions -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open BooleanTest Iteration.Final
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {m n : ℕ}

variable {i j : ℕ}

variable (s : StageData P i)

/-- Below the prefix condition the domain is covered by at most the
current predecessor many slots. The domain itself can be a new set. -/
def SmallSupport (x : P) (D : Next (width i) → Value P) :=
  ∃ R : Index (height i) → Next (width i) → Value P,
    (∀ q ≤ x, ∀ j a b, (R j a).atCond q → (R j b).atCond q → a = b) ∧
    ∀ q ≤ x, ∀ a, (D a).atCond q → (⨆ j, R j a).atCond q

structure Named (s : StageData P i) where
  prev : P
  dom : Next (width i) → Value P
  val : Next (width i) → BitsAt P i
  small : SmallSupport prev dom

instance : Preorder (Named s) where
  le a b := a.prev ≤ b.prev ∧ ∀ q ≤ a.prev, ∀ k, (b.dom k).atCond q →
    (a.dom k).atCond q ∧ ∀ j, (a.val k j).atCond q ↔ (b.val k j).atCond q
  le_refl a := ⟨le_rfl,fun _ _ _ h => ⟨h,fun _ => Iff.rfl⟩⟩
  le_trans a b c e d := by
    refine ⟨e.1.trans d.1,fun q l k m => ?_⟩
    obtain ⟨u,h⟩ := d.2 q (l.trans e.1) k m
    obtain ⟨v,g⟩ := e.2 q l k u
    exact ⟨v,fun j => (g j).trans (h j)⟩

def Named.possible (a : Named s) := {j | ∃ q ≤ a.prev, (a.dom j).atCond q}

theorem Named.bound (a : Named s) : #(a.possible s) ≤ width i := by
  obtain ⟨R,f,g⟩ := a.small
  have hit (j : a.possible s) : ∃ r ≤ a.prev, ∃ k, (R k j.val).atCond r := by
    obtain ⟨q,l,t⟩ := j.property
    obtain ⟨r,d,k,h⟩ := (some_at ..).mp (g q l _ t) q le_rfl
    exact ⟨r,d.trans l,k,h⟩
  choose r l k h using hit
  have inj : Function.Injective (fun j => (r j,k j)) := by
    intro j o e
    obtain ⟨b,c⟩ := Prod.mk.inj e
    have H := h j
    rw [b,c] at H
    exact Subtype.ext (f _ (l o) _ _ _ H (h o))
  exact (mk_le_of_injective inj).trans (Iteration.ListName.prod (infinite _) s.small
    ((mk_ord_toType _).le.trans (height_le _)))

def Step.dom (a : Step s) (j : Next (width i)) :=
  Value.const P (∃ t, (j,t) ∈ a.data.graph)

open Classical in
def Step.label (a : Step s) (j : Next (width i)) :=
  if h : ∃ t, (j,t) ∈ a.data.graph then h.choose else ∅

theorem Step.label_eq (a : Step s) {j t} (h : (j,t) ∈ a.data.graph) :
    a.label s j = t := by
  have e : ∃ t, (j,t) ∈ a.data.graph := ⟨t,h⟩
  rw [label,dite_eq_left e]
  exact a.data.single e.choose_spec h



def Step.name (a : Step s) : Named s where
  prev := a.prev
  dom := a.dom s
  val j := decode s (a.label s j)
  small := by
    obtain ⟨h⟩ := s.collapsed i le_rfl a.data.graph (Order.lt_succ_iff.mp a.data.small)
    let R (k : Index (height i)) (j : Next (width i)) :=
      ⨆ t : a.data.graph, Value.const P (t.val.1 = j) ⊓ h.R k t
    refine ⟨R,?_,?_⟩
    · intro q _ k j l b c
      obtain ⟨r,u,t,e,m⟩ := (some_at ..).mp b q le_rfl
      obtain ⟨v,d,o,f,g⟩ := (some_at ..).mp c r u
      obtain rfl := h.single _ t o _ (Value.down _ d m) g
      exact Eq.trans (Eq.symm e) f
    · intro q _ j b
      obtain ⟨t,g⟩ := b
      apply (some_at ..).mpr
      intro r _
      let o : a.data.graph := ⟨(j,t),g⟩
      obtain ⟨v,d,k,z⟩ := h.onto o r
      exact ⟨v,d,k,pick_at o ⟨rfl,z⟩⟩

theorem Step.name_le (a b : Step s) : a.name s ≤ b.name s ↔ a ≤ b := by
  constructor
  · intro h
    refine ⟨h.1,fun j t m => ?_⟩
    have z := h.2 a.prev le_rfl j ⟨t,m⟩
    obtain ⟨w,g⟩ := z.1
    refine ⟨w,g,fun k q l => ?_⟩
    have e := (h.2 q l j ⟨t,m⟩).2 k
    simp only [name,a.label_eq s g,b.label_eq s m] at e
    exact e
  · intro h
    refine ⟨h.1,fun q l j u => ?_⟩
    obtain ⟨t,m⟩ := u
    obtain ⟨w,g,e⟩ := h.2 j t m
    refine ⟨⟨w,g⟩,fun k => ?_⟩
    simp only [name,a.label_eq s g,b.label_eq s m]
    exact e k q l

/-- Every name for a partial function has a stronger representative whose
domain is ground. Its values may still vary with the preceding generic. -/
theorem Step.dense (a : Named s) : ∃ b : Step s, b.prev = a.prev ∧ b.name s ≤ a := by
  let t (j : Next (width i)) := encode s (a.val j)
  let G := (fun j => (j,t j)) '' a.possible s
  have sz : #G < Order.succ (width i) :=
    Order.lt_succ_iff.mpr (mk_image_le.trans (a.bound s))
  have fn {j u v} (m : (j,u) ∈ G) (g : (j,v) ∈ G) : u = v := by
    obtain ⟨k,_,e⟩ := m
    obtain ⟨l,_,d⟩ := g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
    rfl
  let b : Step s := ⟨a.prev,⟨G,sz,fn⟩⟩
  refine ⟨b,rfl,le_rfl,fun q l j m => ?_⟩
  have hit : (j,t j) ∈ b.data.graph := ⟨j,⟨q,l,m⟩,rfl⟩
  refine ⟨⟨_,hit⟩,fun k => ?_⟩
  simp only [name,b.label_eq s hit,t,decode_encode]

end Continuum.Preparation.Batch
end
