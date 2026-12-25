import Continuum.PetalChart

/-! # Uniform numbering of the three supports in a family of possible readings -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {P R V I J X Y : Type} [Preorder P] [Preorder R]
    {s : I → Set V} {idx : I → Kappa} {a : I → P} {root : Set V} {p : P}

open Function

open Iteration.Prescribe (Raw)
variable {K : Type}

abbrev Sites (V X Y : Type) := V ⊕ X ⊕ Y

def vertices (u : Recipe (Raw V X Y)) := ⋃ t : u, t.val.2.1.1.supp
def coords (u : Recipe (Raw V X Y)) := ⋃ t : u, t.val.2.1.2.supp
def stages (u : Recipe (Raw V X Y)) := ⋃ t : u, t.val.2.2.supp

def sites (u : Recipe (Raw V X Y)) : Set (Sites V X Y) :=
  combinedSupport (vertices u) (combinedSupport (coords u) (stages u))

def atX : X → Sites V X Y := Sum.inr ∘ Sum.inl
def atY : Y → Sites V X Y := Sum.inr ∘ Sum.inr

@[simp] theorem left_site (u : Recipe (Raw V X Y)) : Sum.inl ⁻¹' sites u = vertices u := by
  ext
  simp [sites,combinedSupport]

@[simp] theorem mid_site (u : Recipe (Raw V X Y)) : atX ⁻¹' sites u = coords u := by
  ext
  simp [sites,combinedSupport,atX]

@[simp] theorem right_site (u : Recipe (Raw V X Y)) : atY ⁻¹' sites u = stages u := by
  ext
  simp [sites,combinedSupport,atY]

theorem sites_count {u : Recipe (Raw V X Y)} (h : u.Countable) : (sites u).Countable := by
  let _ := h.to_subtype
  have v : (vertices u).Countable := countable_iUnion fun t => t.val.2.1.1.finite.countable
  have a : (coords u).Countable := countable_iUnion fun t => t.val.2.1.2.fin.countable
  have b : (stages u).Countable := countable_iUnion fun t => t.val.2.2.fin.countable
  exact (v.image _).union (((a.image Sum.inl).union (b.image Sum.inr)).image _)

structure Layouts (I V X Y : Type) where
  q : Layout I V
  a : Layout I X
  b : Layout I Y

namespace Layouts
variable (d : Layouts I V X Y)

abbrev RawAt := Raw d.q.Single d.a.Single d.b.Single

def sub (e : J → I) : Layouts J V X Y := ⟨d.q.sub e,d.a.sub e,d.b.sub e⟩

def Fits (n : I → Recipe (Raw V X Y)) (r : Set (Sites V X Y)) :=
  d.q.Fits (vertices ∘ n) (Sum.inl ⁻¹' r) ∧ d.a.Fits (coords ∘ n) (atX ⁻¹' r) ∧
    d.b.Fits (stages ∘ n) (atY ⁻¹' r)

def number (i : I) (u : Recipe (Raw V X Y)) : Recipe d.RawAt :=
  Recipe.move (Level.pull _ (d.q.single i) (d.a.single i) (d.b.single i)) u

def expand (i : I) (u : Recipe d.RawAt) : Recipe (Raw V X Y) :=
  Recipe.move (Level.push (fun _ => ∅) (d.q.single i) (d.a.single i) (d.b.single i)) u

variable {d} {n : I → Recipe (Raw V X Y)} {r : Set (Sites V X Y)}

theorem Fits.sub (h : d.Fits n r) (e : J → I) : (d.sub e).Fits (n ∘ e) r :=
  ⟨h.1.sub e,h.2.1.sub e,h.2.2.sub e⟩

theorem Fits.recover (h : d.Fits n r) (i : I) : d.expand i (d.number i (n i)) = n i := by
  apply Recipe.move_undo
  intro k t m
  have v := h.1.1 i
  have a := h.2.1.1 i
  have b := h.2.2.1 i
  let x : n i := ⟨(k,t),m⟩
  apply Level.push_pull
  · rw [v]; exact fun _ e => mem_iUnion.mpr ⟨x,e⟩
  · rw [a]; exact fun _ e => mem_iUnion.mpr ⟨x,e⟩
  · rw [b]; exact fun _ e => mem_iUnion.mpr ⟨x,e⟩

end Layouts



theorem Plenty.layouts {n : I → Recipe (Raw V X Y)} {r : Set (Sites V X Y)}
    (h : Plenty (sites ∘ n) idx a r p) (A : Arithmetic ℵ₁ (ℵ_ 2))
    (f : Factors (ℵ_ 2) P) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (small : ∀ i, (n i).Countable) :
    ∃ q ≤ p, ∃ (J : Type) (e : J ↪ I) (d : Layouts J V X Y) (u : Recipe d.RawAt),
      Plenty (sites ∘ n ∘ e) (idx ∘ e) (a ∘ e) r q ∧
      d.Fits (n ∘ e) r ∧ ∀ i, d.expand i u = n (e i) := by
  have sm (i) : (sites (n i)).Countable := sites_count (small i)
  have v (i) : (vertices (n i)).Countable := by
    rw [← left_site]
    exact (sm i).preimage Sum.inl_injective
  have x (i) : (coords (n i)).Countable := by
    rw [← mid_site]
    exact (sm i).preimage (Sum.inr_injective.comp Sum.inl_injective)
  have y (i) : (stages (n i)).Countable := by
    rw [← right_site]
    exact (sm i).preimage (Sum.inr_injective.comp Sum.inr_injective)
  obtain ⟨o,l,J,g,c,h₁,b₁⟩ := h.layout A f ch (vertices ∘ n) v Sum.inl
    (fun i => (left_site _).symm)
  obtain ⟨t,k,K,e,b,h₂,b₂⟩ := h₁.layout A f ch (coords ∘ n ∘ g) (fun _ => x _) atX
    (fun i => (mid_site _).symm)
  obtain ⟨w,m,H,j,z,h₃,b₃⟩ := h₂.layout A f ch (stages ∘ n ∘ g ∘ e) (fun _ => y _) atY
    (fun i => (right_site _).symm)
  let y := (j.trans e).trans g
  let d : Layouts H V X Y := ⟨c.sub (j.trans e),b.sub j,z⟩
  have cover : d.Fits (n ∘ y) r := ⟨b₁.sub (j.trans e),b₂.sub j,b₃⟩
  have size : #(Recipe d.RawAt) ≤ ℵ₁ := by
    unfold Recipe
    rw [mk_set,← ch]
    exact power_le_power_left two_ne_zero mk_le_aleph0
  obtain ⟨q,v,Z,i,u,h₄,fix⟩ := h₃.chooseKey A f (fun x => d.number x (n (y x))) size
  refine ⟨q,v.trans (m.trans (k.trans l)),Z,i.trans y,d.sub i,u,h₄,cover.sub i,?_⟩
  intro a
  exact (congrArg (d.expand (i a)) (fix a).1.symm).trans (cover.recover (i a))

end Continuum.Preparation
end
