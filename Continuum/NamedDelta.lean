import Continuum.ReadingFamily

/-! # The common ordinal bound before the choice of a coloring over the named tower -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value Sealing
variable {P R V I J X Y : Type} [Preorder P] [Preorder R]
    {s : I → Set V} {idx : I → Kappa} {a : I → P} {root : Set V} {p : P}

open Function

open Iteration.Prescribe (Raw)
variable {K : Type}

open Iteration.Prescribe SmallName BooleanTest Test
open Iteration.Prescribe.Whole

open FiniteHeight.Tower.Eval
variable {D : Type} {C : Cells 1 P} {π : Projection P ArrayOrder}

variable {L : LabelsAt P V} {ρ : Projection R P} {E : EventualMaps (Whole L X Y) R}

open FiniteHeight (Points)

theorem missing_tag {j : Points 1} {b : Bool}
    (miss : (lit (keyName C j) b)ᶜ.atCond p) {v : Addresses} {i : Mu} {q : P}
    (l : q ≤ p) (h : (marked C v i).atCond q) : addressTag j b ≠ i := by
  obtain ⟨d,rfl,m⟩ := marked_at.mp h
  intro e
  obtain ⟨rfl,rfl⟩ := tag_inj e
  exact miss _ l m

def FreePositions {D : Type} (list : I → D → Addresses) (tag : D → Mu)
    (f : Fin 3 → I) (z : Addresses → Mu → Mu) :=
  ∀ l, Free (Tags.G (tag l)) z (list (f 0) l) (list (f 1) l) (list (f 2) l)

theorem named_delta (cl : ShortClosed ℵ₁ P) (cc : ρ.QuotientCC ℵ₁)
    (A : Arithmetic ℵ₁ (ℵ_ 2)) (fac : Factors (ℵ_ 2) P) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    {E : EventualMaps (Whole (keyLabels π C) X Y) R} (fix : FixedHead ρ E)
    (x : Kappa → Real R) {j : Points 1} {b : Bool} (miss : (lit (keyName C j) b)ᶜ.atCond p) :
    ∃ q ≤ p, ∃ (I : Type) (idx : I → Kappa) (a : I → P)
      (s : I → Set (Sites Addresses X Y)) (root : Set (Sites Addresses X Y))
      (D : Type) (_ : Countable D) (list : I → D → Addresses) (tag : D → Mu) (β : Mu),
      Plenty s idx a root q ∧ (∀ i, #(s i) < ℵ₁) ∧
      (∀ i, Injective (list i)) ∧ (∀ i k, s i ∩ s k ⊆ root → ∀ l m, list i l ≠ list k m) ∧
      (∀ l, addressTag j b ≠ tag l) ∧ Labels.zero < β ∧
      ∀ (f : Fin 3 → I), Apart s root f → ∀ t : P, (∀ i, t ≤ a (f i)) →
        (∀ z, (π.proj t).Matches (uncurry z) → FreePositions list tag f z) →
        ∀ w, ρ.proj w ≤ t →
          (edges x β (idx (f 0)) (idx (f 1)) (idx (f 2))).atCond w := by
  obtain ⟨q,l,γ,I,m,y,n,r,z,h⟩ := level_recipes cl cc A fac fix x p
  obtain ⟨v,k,J,g,d,u,w,c,eq⟩ := z.layouts A fac ch (fun i => (h i).2.1)
  obtain ⟨o,m',K,e,a,U,many,ok⟩ := w.prefixes A fac ch cl π C d.q
  obtain ⟨lab,freeze⟩ := d.q.freeze U π C
  obtain ⟨β,pos,bound⟩ := d.bound u lab (keyLabels π C) ρ
  let t := g ∘ e
  let list := fun i => d.q.list (e i)
  let tag := fun l => U.tag (.inr l)
  refine ⟨o,m'.trans (k.trans l),K,m ∘ t,a,sites ∘ n ∘ t,r,d.q.L,d.q.list_small,list,tag,
    β,many,?_,?_,?_,?_,pos,?_⟩
  · exact fun i => lt_aleph_one_iff.mpr (mk_le_aleph0_iff.mpr
      (sites_count (h (t i)).2.1).to_subtype)
  · intro i l m a
    exact Sum.inr.inj ((d.q.single _).injective a)
  · intro i k sub l m same
    have mem (i l) : Sum.inl (list i l) ∈ sites (n (t i)) := by
      have j : list i l ∈ vertices (n (t i)) := by
        change list i l ∈ (vertices ∘ n ∘ g) (e i)
        rw [← c.1.1]
        exact ⟨.inr l,rfl⟩
      exact Or.inl ⟨_,j,rfl⟩
    exact c.1.2 (e i) l (sub ⟨mem i l,by
      change Sum.inl (list i l) ∈ sites (n (t k))
      rw [same]
      exact mem k m⟩)
  · obtain ⟨i,_⟩ := many.one
    exact fun l => missing_tag miss ((ok i).1.trans (h (t i)).1) ((ok i).2.1 (.inr l))
  · intro f apart t' below free
    have sep : d.Separate (e ∘ f) := c.separate apart
    have fr := freeze (e ∘ f) sep.q t' (fun i => (ok _).2.down (below i)) free
    refine bound (e ∘ f) sep t' fr (E.read γ) (fix γ) (fun i => x (m (t (f i)))) ?_
    intro i y z
    rw [eq]
    exact ((h _).2.2 y z).down ((below i).trans (ok _).1)

end Continuum.Preparation
end
