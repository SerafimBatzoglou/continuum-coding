module

public import Continuum.Hypergraph

/-! # Sections 2.3 and 2.5. The first split of a whole copy -/

@[expose] public section

namespace Continuum

universe u v w z
open Hub

variable {V : Type u} {U : Type v} {I : Type w} {H : Type z}
variable [LinearOrder H]

/-- A triple's functions agree below h. -/
def Together (z : I → H → U) (h : H) (x y w : I) : Prop :=
  ∀ l < h, z x l = z y l ∧ z x l = z w l

/-- For proper G the witnessing height is the first nonconstant height. -/
def Free (G : Triples U) (z : I → H → U) : Triples I := fun x y w =>
  ∃ h, Together z h x y w ∧ G (z x h) (z y h) (z w h)

/-- A split of the whole family cannot separate two of the three vertices
on an edge if the other two still agree. -/
private theorem first_edge {G : Triples U} {z : I → H → U}
    (good : ProperTriples G) {x y w : I} {h : H}
    (early : Together z h x y w) (e : Free G z x y w) :
    (z x h = z y h ∧ z x h = z w h) ∨ G (z x h) (z y h) (z w h) := by
  obtain ⟨l, before, edge⟩ := e
  rcases lt_trichotomy h l with lt | eq | gt
  · exact Or.inl (before _ lt)
  · exact Or.inr (eq.symm ▸ edge)
  · exact ((good _ _ _ edge).1 (early _ gt).1).elim

/-- No injectivity assumption on the family of functions is needed. -/
theorem copy_at_first_split [WellFoundedLT H] [Nonempty V]
    {D : Graph V} {G : Triples U} {z : I → H → U}
    (good : ProperTriples G) (hc : Copy (J D) (Free G z)) :
    Copy (J D) G := by
  obtain ⟨f, _, hp⟩ := hc
  let diff : Set H := {h | ∃ v, z (f c) h ≠ z (f v) h}
  have hd : diff.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨h, _, edge⟩ := hp c d (node v) (center D (by simp) (by simp) (by simp))
    exact ⟨h, d, (good _ _ _ edge).1⟩
  obtain ⟨h, ⟨a, ha⟩, minimal⟩ := wellFounded_lt.has_min diff hd
  let g := fun v => z (f v) h
  have small (v : Hub V) (l : H) (hl : l < h) : z (f c) l = z (f v) l := by
    by_contra ne
    exact minimal l ⟨v, ne⟩ hl
  have dich (x y w : Hub V) (edge : J D x y w) :
      (g x = g y ∧ g x = g w) ∨ G (g x) (g y) (g w) :=
    first_edge good (h := h) (fun l hl =>
      ⟨(small x l hl).symm.trans (small y l hl),
       (small x l hl).symm.trans (small w l hl)⟩) (hp x y w edge)
  have ha' : g c ≠ g a := ha
  have sep (x : Hub V) (hx : x ≠ c) : g c ≠ g x := by
    by_cases he : x = a
    · exact he.symm ▸ ha'
    have na : a ≠ c := fun he => ha' (congrArg g he.symm)
    have e := (dich c x a (center D he hx na)).resolve_left (fun both => ha' both.2)
    exact (good _ _ _ e).1
  have inj : Function.Injective g := by
    intro x y hxy
    by_contra ne
    by_cases hx : x = c
    · subst x
      exact sep y (Ne.symm ne) hxy
    by_cases hy : y = c
    · subst y
      exact sep x ne hxy.symm
    have e := (dich c x y (center D ne hx hy)).resolve_left (fun both => sep x hx both.1)
    exact (good _ _ _ e).2.2 hxy
  exact ⟨g, inj, fun x y w e =>
    (dich x y w e).resolve_left (fun both => e.1.1 (inj both.1))⟩

/-- All the branches agree up to h within each color. -/
def PrefixColors {C : Type*} (z : I → H → U) (h : H) (color : I → C) : Prop :=
  ∀ x y, color x = color y → ∀ l < h, z x l = z y l

/-- A copy of a pattern among low triples in a single cell. -/
def MonoCopy {A : Type*} {C : Type*} (pat : Triples A) (low : Triples I)
    (color : I → C) : Prop :=
  ∃ f : A → I, Function.Injective f ∧ (∀ x y, color (f x) = color (f y)) ∧
    ∀ x y w, pat x y w → low (f x) (f y) (f w)

/-- §2.5, at a fixed height. The low predicate need only be controlled on
triples of distinct indices. -/
theorem excludes_mono [WellFoundedLT H] [Nonempty V] {C : Type*}
    {D : Graph V} {G : Triples U} {z : I → H → U}
    {low : Triples I} {h : H} {color : I → C}
    (good : ProperTriples G) (avoids : ¬ Copy (J D) G)
    (pref : PrefixColors z h color)
    (bound : ∀ x y w, Distinct x y w → Together z h x y w → low x y w → Free G z x y w) :
    ¬ MonoCopy (J D) low color := by
  rintro ⟨f, inj, mono, hp⟩
  apply avoids
  apply copy_at_first_split (z := z) good
  refine ⟨f, inj, ?_⟩
  intro x y w e
  exact bound _ _ _ ⟨inj.ne e.1.1, inj.ne e.1.2.1, inj.ne e.1.2.2⟩
    (fun l hl => ⟨pref _ _ (mono x y) l hl, pref _ _ (mono x w) l hl⟩) (hp _ _ _ e)

end Continuum
