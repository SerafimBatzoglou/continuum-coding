module

public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Section 2.1. Recovering a graph from an injective copy of its triples

Copies only have to send edges to edges. The converse is never assumed.
-/

@[expose] public section

namespace Continuum

universe u v w
abbrev Graph (V : Type u) := V → V → Prop
abbrev Triples (V : Type u) := V → V → V → Prop

variable {V : Type u} {U : Type v} {T : Type w}

/-- An injective edge-preserving map, allowing additional edges in the target. -/
def Copy (A : Triples V) (B : Triples U) : Prop :=
  ∃ f : V → U, Function.Injective f ∧ ∀ x y z, A x y z → B (f x) (f y) (f z)

theorem Copy.trans {A : Triples V} {B : Triples U} {C : Triples T}
    (ab : Copy A B) (bc : Copy B C) : Copy A C := by
  obtain ⟨f, hf, h⟩ := ab
  obtain ⟨g, hg, k⟩ := bc
  exact ⟨g ∘ f, hg.comp hf, fun x y z e => k _ _ _ (h x y z e)⟩

def GraphCopy (A : Graph V) (B : Graph U) : Prop :=
  ∃ f : V → U, Function.Injective f ∧ ∀ x y, A x y → B (f x) (f y)

def Distinct (x y z : V) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

def ProperTriples (A : Triples V) : Prop := ∀ x y z, A x y z → Distinct x y z

/-- A graph with an edge off each finite set, as on the infinite spine. -/
def Rich (A : Graph V) : Prop :=
  ∀ s : Set V, s.Finite → ∃ x y, x ∉ s ∧ y ∉ s ∧ x ≠ y ∧ A x y

def TriangleFree (A : Graph V) : Prop := ∀ x y z, A x y → A y z → A z x → False

inductive Hub (V : Type u) where
  | c
  | d
  | node (v : V)

namespace Hub

def link (D : Graph V) : Triples (Hub V)
  | d, node x, node y => D x y
  | node x, d, node y => D x y
  | node x, node y, d => D x y
  | _, _, _ => False

/-- The hypergraph J(D) from the manuscript, with all three orders of the d-slot. -/
def J (D : Graph V) : Triples (Hub V) := fun x y z =>
  Distinct x y z ∧ (x = c ∨ y = c ∨ z = c ∨ link D x y z)

theorem proper (D : Graph V) : ProperTriples (J D) := fun _ _ _ h => h.1

theorem center (D : Graph V) {x y : Hub V} (h : x ≠ y) (hx : x ≠ c) (hy : y ≠ c) :
    J D c x y :=
  ⟨⟨Ne.symm hx, Ne.symm hy, h⟩, Or.inl rfl⟩

@[simp] theorem d_edge {D : Graph V} {x y : V} :
    J D d (node x) (node y) ↔ x ≠ y ∧ D x y := by
  simp [J, Distinct, link]

private theorem not_node {D : Graph V} {x y z : Hub V}
    (hy : y ∉ ({c, d} : Set (Hub V))) (hz : z ∉ ({c, d} : Set (Hub V)))
    (h : J D x y z) : x = c ∨ x = d := by
  cases y <;> cases z <;> cases x <;> simp_all [J, link]

/-- Only the two hubs can support a link meeting all complements of finite sets.
The link of d has no triangle after removing c. -/
theorem recover_map {A : Graph V} {B : Graph U} (ha : ∀ v, ¬ A v v) (hr : Rich A)
    (ht : TriangleFree B) {f : Hub V → Hub U} (hf : Function.Injective f)
    (hp : ∀ x y z, J A x y z → J B (f x) (f y) (f z)) :
    ∃ g : V → U, (∀ v, f (node v) = node (g v)) ∧ Function.Injective g ∧
      ∀ x y, A x y → B (g x) (g y) := by
  let s := (fun v => f (node v)) ⁻¹' ({c, d} : Set (Hub U))
  have ni : Function.Injective (@node V) := fun _ _ h => node.inj h
  have fs : s.Finite := ((Set.finite_singleton d).insert c).preimage (hf.comp ni).injOn
  obtain ⟨x, y, hx, hy, hxy, edge⟩ := hr s fs
  have ch : f c = c ∨ f c = d :=
    not_node hx hy (hp _ _ _ (center A (by simpa using hxy) (by simp) (by simp)))
  have dh : f d = c ∨ f d = d :=
    not_node hx hy (hp _ _ _ (d_edge.mpr ⟨hxy, edge⟩))
  have cd : f c ≠ f d := hf.ne (by simp)
  have hn (v : V) : ∃ u, f (node v) = node u := by
    have h1 : f (node v) ≠ f c := hf.ne (by simp)
    have h2 : f (node v) ≠ f d := hf.ne (by simp)
    cases h : f (node v) with
    | node u => exact ⟨u, rfl⟩
    | c => grind
    | d => grind
  choose g hg using hn
  have inj : Function.Injective g := by
    intro a b hab
    apply ni
    apply hf
    rw [hg, hg, hab]
  have fc : f c = c := by
    rcases ch with h | h
    · exact h
    have all (a b : V) (hab : a ≠ b) : B (g a) (g b) := by
      have e := hp c (node a) (node b) (center A (by simpa using hab) (by simp) (by simp))
      rw [h, hg, hg, d_edge] at e
      exact e.2
    obtain ⟨z, _, hz, _⟩ := hr {x, y} ((Set.finite_singleton y).insert x)
    simp at hz
    exact (ht _ _ _ (all x y hxy) (all y z (Ne.symm hz.2)) (all z x hz.1)).elim
  have fd : f d = d := dh.resolve_left (fc ▸ cd.symm)
  refine ⟨g, hg, inj, ?_⟩
  intro a b e
  have hab : a ≠ b := by
    rintro rfl
    exact ha a e
  have h := hp d (node a) (node b) (d_edge.mpr ⟨hab, e⟩)
  rw [fd, hg, hg, d_edge] at h
  exact h.2

theorem recover {A : Graph V} {B : Graph U} (ha : ∀ v, ¬ A v v) (hr : Rich A)
    (ht : TriangleFree B) (hc : Copy (J A) (J B)) : GraphCopy A B := by
  obtain ⟨_,hf,hp⟩ := hc
  obtain ⟨g,_,a⟩ := recover_map ha hr ht hf hp
  exact ⟨g,a⟩

def map (f : V → U) : Hub V → Hub U
  | c => c
  | d => d
  | node v => node (f v)

theorem map_injective {f : V → U} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro x y
  cases x <;> cases y <;> simp [map, hf.eq_iff]

theorem liftCopy {A : Graph V} {B : Graph U} (h : GraphCopy A B) :
    Copy (J A) (J B) := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨map f, map_injective hf, ?_⟩
  rintro x y z ⟨⟨h₁, h₂, h₃⟩, h⟩
  have hi := map_injective hf
  refine ⟨⟨hi.ne h₁, hi.ne h₂, hi.ne h₃⟩, ?_⟩
  rcases h with rfl | rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr ?_))
    cases x <;> cases y <;> cases z <;> simp [link, map] at h ⊢ <;> exact he _ _ h

end Hub
end Continuum
