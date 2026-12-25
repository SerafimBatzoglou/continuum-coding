module

public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section

/-!
# Section 3. Eliminating the proposed key and counting

This module works with the typed semantics of the challenges, with the
cardinals already fixed. The two certificate checkers are arbitrary.
No claim about first-order syntax is needed in this file.
-/

namespace Continuum

open Cardinal

abbrev Mu := (ℵ₁ : Cardinal.{0}).ord.ToType
abbrev Kappa := (ℵ_ 2 : Cardinal.{0}).ord.ToType
abbrev Lambda := (ℵ_ 3 : Cardinal.{0}).ord.ToType
abbrev RealCode := Set ℕ

namespace Challenge

universe u v w
variable {I : Type u} {E : Type v} {D : Type w}
variable (positive : I → E → Prop)
variable (dec : Set I → Lambda → RealCode → D → Prop)

/-- All bits for which there is a positive witness. -/
def truth : Set I := {i | ∃ e, positive i e}

/-- A proposed key, with one correct positive certificate per member. -/
def Certified (a : Set I) (W : a → E) : Prop :=
  ∀ i : a, positive i.val (W i)

/-- The escape when a genuinely positive bit is missing. -/
def Misses (a : Set I) : Prop :=
  ∃ i, i ∉ a ∧ ∃ e, positive i e

/-- Quantification over proposals realizes the predicate at the true key. -/
theorem eliminate (test : Set I → Prop) :
    (∀ (a : Set I) (W : a → E), Certified positive a W →
        Misses positive a ∨ test a) ↔ test (truth positive) := by
  constructor
  · intro h
    let W : truth positive → E := fun i => Classical.choose i.property
    rcases h _ W (fun i => Classical.choose_spec i.property) with ⟨i, hne, hw⟩ | ht
    · exact (hne hw).elim
    · exact ht
  · intro ht a W hw
    by_cases h : Misses positive a
    · exact Or.inl h
    · have he : a = truth positive := by
        ext i
        exact ⟨fun hi => ⟨W ⟨i, hi⟩, hw ⟨i, hi⟩⟩,
          fun hi => by_contra fun hne => h ⟨i, hne, hi⟩⟩
      exact Or.inr (he.symm ▸ ht)

/-- This is the lower-bound challenge restricted to families of reals.
For a general challenge one takes its real members. -/
def Outside : Prop :=
  ∀ X : Set RealCode, #X < ℵ_ 3 → ∃ r, r ∉ X

theorem outside_iff : Outside ↔ (ℵ_ 3 : Cardinal.{0}) ≤ 𝔠 := by
  rw [← mk_set_nat]
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨r, hr⟩ := h Set.univ (by simpa using hlt)
    exact hr (Set.mem_univ r)
  · intro h X hx
    by_contra! hall
    have he : X = Set.univ := Set.eq_univ_of_forall hall
    rw [he, mk_univ] at hx
    exact hx.not_ge h

/-- Coverage and functionality. Several ordinals can name the same real. -/
def Good (a : Set I) : Prop :=
  (∀ x, ∃ b w, dec a b x w) ∧
  ∀ b x y u v, dec a b x u → dec a b y v → x = y

/-- The two conditions use opposite inequalities and are independent. -/
theorem upper {a : Set I} (h : Good dec a) : 𝔠 ≤ (ℵ_ 3 : Cardinal.{0}) := by
  choose b w hw using h.1
  have inj : Function.Injective b := by
    intro x y he
    exact h.2 (b y) x y (w x) (w y) (he ▸ hw x) (hw y)
  have hle := mk_le_of_injective inj
  unfold RealCode Lambda at hle
  rwa [mk_ord_toType, mk_set_nat] at hle

/-- The typed condition after supplying the correct cardinal data and
separating the independent lower-bound conjunct. -/
def Holds : Prop :=
  Outside ∧ ∀ (a : Set I) (W : a → E), Certified positive a W →
    Misses positive a ∨ Good dec a

theorem holds_iff :
    Holds positive dec ↔ (ℵ_ 3 : Cardinal.{0}) ≤ 𝔠 ∧ Good dec (truth positive) := by
  rw [Holds, outside_iff, eliminate]

theorem continuum_eq (h : Holds positive dec) :
    (2 ^ ℵ₀ : Cardinal.{0}) = ℵ_ 3 := by
  obtain ⟨hl, hg⟩ := (holds_iff positive dec).mp h
  exact le_antisymm (upper dec hg) hl

end Challenge
end Continuum
