import Continuum.RecipeSupports

/-! # One bound for all later choices of separated triples -/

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

abbrev Layout.model (c : Layout I V) : Chart (Fin 3) c.Triple :=
  ⟨c.R,c.L,c.root_small,c.list_small,Embedding.refl _⟩

namespace Layouts
variable {d : Layouts I V X Y} {f : Fin 3 → I}

abbrev model (d : Layouts I V X Y) : Numbering (Fin 3) d.q.Triple d.a.Triple d.b.Triple :=
  ⟨d.q.model,d.a.model,d.b.model⟩

structure Separate (d : Layouts I V X Y) (f : Fin 3 → I) : Prop where
  q : d.q.Separate f
  a : d.a.Separate f
  b : d.b.Separate f

theorem Fits.separate {n : I → Recipe (Raw V X Y)} {r : Set (Sites V X Y)}
    (h : d.Fits n r) (g : Apart (sites ∘ n) r f) : d.Separate f := by
  refine ⟨h.1.separate (g.map Sum.inl ?_),h.2.1.separate (g.map atX ?_),
    h.2.2.separate (g.map atY ?_)⟩ <;> intro i <;> simp

abbrev Separate.numbering (h : d.Separate f) : Numbering (Fin 3) V X Y :=
  ⟨h.q.chart,h.a.chart,h.b.chart⟩

theorem Separate.expand_eq (h : d.Separate f) (u : Recipe d.RawAt) (k : Fin 3) :
    h.numbering.expand (fun _ => ∅) k u = d.expand (f k) u := by
  unfold Numbering.expand numbering expand
  dsimp only
  erw [h.q.single_eq,h.a.single_eq,h.b.single_eq]
  rfl

def tripleOf {c : Layout I V} (sep : c.Separate f) : c.Triple ↪ V :=
  sep.chart.triple (Embedding.refl _)

/-- The model of the three petals depends only on the numbered positions.
In particular β can be selected before any color has been decided. -/
theorem bound (d : Layouts I V X Y) (u : Recipe d.RawAt) (l : Set d.q.Triple → RealCode)
    (L : LabelsAt P V) (π : Projection R P) :
    ∃ β : Mu, Labels.zero < β ∧
    ∀ (f : Fin 3 → I) (h : d.Separate f) (p : P), Frozen L p l (tripleOf h.q) →
      ∀ (F : Map (Whole L X Y) R),
      (∀ s, F (pull (head L X Y) (cone s)) = pull π (cone s)) →
      ∀ (x : Fin 3 → Real R),
      (∀ i, EqualReal π p (x i) (Map.real F (readsRaw L (d.expand (f i) u)))) →
      ∀ r, π.proj r ≤ p → (low (columns (x 0) (x 1) (x 2)) β).atCond r := by
  obtain ⟨β,pos,b⟩ := Bits.uniform_bound (commonBits d.model u l)
  refine ⟨β,pos,?_⟩
  intro f h p ok F fix x read
  refine local_bound_at h.numbering u l L π b p (Embedding.refl _) ok F fix x ?_
  intro i
  rw [h.expand_eq]
  exact read i

end Layouts

end Continuum.Preparation
end
