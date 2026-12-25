import Continuum.AntichainBound

/-! # Collecting simultaneous witnesses on a smaller cone -/

namespace Continuum
open Cardinal
variable {κ μ : Cardinal.{0}} {P : Type} [Preorder P]

/-- Collection at one size only. Forcing can collapse intermediate
cardinals, so collection at a larger size need not follow. -/
def CollectsAt (κ : Cardinal.{0}) (P : Type) [Preorder P] : Prop :=
  ∀ (I : Type), #I ≤ κ → ∀ (s : I → Set P) (p : P),
    ∃ q ≤ p, ∃ t : I → Set P, (∀ i, t i ⊆ s i) ∧ (∀ i, #(t i) ≤ κ) ∧
      ∀ i r, r ≤ q → r ∈ s i → ∃ u ∈ t i, Compatible r u

/-- For a family of at most μ sets of conditions, shrink the cone once.
Each set then has at most μ representatives predense below all its
members in that cone. We use this at every infinite μ from κ upwards. -/
def Collects (κ : Cardinal.{0}) (P : Type) [Preorder P] : Prop :=
  ∀ μ : Cardinal.{0}, κ ≤ μ → ℵ₀ ≤ μ → ∀ (I : Type), #I ≤ μ → ∀ (s : I → Set P) (p : P),
    ∃ q ≤ p, ∃ t : I → Set P, (∀ i, t i ⊆ s i) ∧ (∀ i, #(t i) ≤ μ) ∧
      ∀ i r, r ≤ q → r ∈ s i → ∃ u ∈ t i, Compatible r u

theorem Collects.here (h : Collects κ P) (inf : ℵ₀ ≤ κ) : CollectsAt κ P :=
  h κ le_rfl inf

theorem Collects.mono (h : Collects κ P) (l : κ ≤ μ) : Collects μ P :=
  fun _ k => h _ (l.trans k)

theorem CollectsAt.select (h : CollectsAt κ P) (inf : ℵ₀ ≤ κ) {I : Type}
    (size : #I ≤ κ) (s : I → Set P) (p : P) :
    ∃ q ≤ p, ∃ t : I → Set P, (∀ i, t i ⊆ s i) ∧ #(Σ i, ↥(t i)) ≤ κ ∧
      ∀ i r, r ≤ q → r ∈ s i → ∃ u ∈ t i, Compatible r u := by
  obtain ⟨q,l,t,b,z,d⟩ := h I size s p
  refine ⟨q,l,t,b,?_,d⟩
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans
    ((mul_le_mul' size (ciSup_le' z)).trans_eq (mul_eq_self inf))

theorem Collects.select (h : Collects κ P) (inf : ℵ₀ ≤ κ) {I : Type}
    (size : #I ≤ κ) (s : I → Set P) (p : P) :
    ∃ q ≤ p, ∃ t : I → Set P, (∀ i, t i ⊆ s i) ∧ #(Σ i, ↥(t i)) ≤ κ ∧
      ∀ i r, r ≤ q → r ∈ s i → ∃ u ∈ t i, Compatible r u :=
  (h.here inf).select inf size s p

theorem AntichainBound.collects (h : AntichainBound κ P) : Collects κ P := by
  intro μ le _ I _ s p
  choose t sub anti pred using fun i => antichain (s i)
  exact ⟨p,le_rfl,t,sub,fun i => (h _ (anti i)).trans le,fun i r _ => pred i r⟩

theorem CCC.collects (h : CCC P) (inf : ℵ₀ ≤ κ) : Collects κ P := (h.bound inf).collects

theorem ChainCondition.collects (h : ChainCondition κ P) : Collects κ P := h.bound.collects

end Continuum
