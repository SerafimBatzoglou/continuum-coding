import Continuum.SixClauses

/-! # The six clauses using arbitrary names for clubs -/

noncomputable section
namespace Continuum.StationaryName
open Cardinal Set Value BooleanTest
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] {p : P}

/-- Use all club names in the prefix to form the tag. -/
def internalTag (Y : Name κ P) : Value P where
  atCond := StationaryAt Y
  down l h := fun _ k => h _ (k.trans l)
  regular := by
    intro p m q l c h
    apply Value.regular
    intro r k
    obtain ⟨s,d,g⟩ := m _ (k.trans l)
    exact ⟨s,d,g s le_rfl c (h.down (d.trans k))⟩

theorem miss_club {Y : Name κ P} (h : ¬ (internalTag Y).atCond p) :
    ∃ r ≤ p, ∃ c : Name κ P, ClubAt c r ∧ ((⨆ i, Y i ⊓ c i)ᶜ).atCond r := by
  change ¬ StationaryAt Y p at h
  unfold StationaryAt at h
  push Not at h
  obtain ⟨q,l,c,m,k⟩ := h
  rw [some_at] at k
  unfold SmallName.dense at k
  push Not at k
  obtain ⟨r,d,g⟩ := k
  refine ⟨r,d.trans l,c,m.down d,?_⟩
  intro t e w
  obtain ⟨s,a,i,v⟩ := (some_at ..).mp w t le_rfl
  exact g s (a.trans e) i v

end Continuum.StationaryName

namespace Continuum.Preparation
open Value StationaryName FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
open Iteration.Final (Output K Clauses)

/-- The internal six clauses, with the negative witness quantified over
club names in the final model. -/
structure NamedClauses (n : ℕ) (P : Type) [Preorder P] : Prop where
  lower : ∀ Y : Points (n+1) → ℕ → Value P, ∃ x : ℕ → Value P, ∀ i p,
    ¬ ∀ k, Iteration.Final.Same p (x k) (Y i k)
  total : ∀ b : Output (n+1), ∃ Y d, graph (n := n) P b Y d = ⊤
  onto : ∀ Y : Name (K (n+1)) P, ∃ b d, graph (n := n) P b Y d = ⊤
  unique : ∀ b Y Z d e p, (graph (n := n) P b Y d).atCond p →
    (graph P b Z e).atCond p → (∀ i, Iteration.Final.Same p (Y i) (Z i)) ∧
      Iteration.Final.Same p d e
  positive : ∀ b Y p, (graph (n := n) P b Y ⊤).atCond p → StationaryAt Y p
  negative : ∀ b Y p, (graph (n := n) P b Y ⊥).atCond p → ((internalTag Y)ᶜ).atCond p

theorem of_clauses {n : ℕ} {P : Type} [Preorder P] (s : Clauses n P) :
    NamedClauses n P := by
  refine ⟨s.lower,s.total,s.onto,s.unique,s.positive,?_⟩
  intro b Y p g q l st
  obtain ⟨t,k,C,hC,miss⟩ := s.negative b Y p g q l
  obtain ⟨v,u,i,a,c⟩ := (some_at ..).mp (st t k _ (ground hC t)) t le_rfl
  exact miss i c v u a

end Continuum.Preparation
end
