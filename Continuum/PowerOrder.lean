module

public import Continuum.Comparison

/-! # The power-set part of Theorem C and both definitions of the ideal -/

@[expose] public section
namespace Continuum.FiniteHeight.Template
open Language

variable {m : ℕ} (F : Matrix (Params m))

theorem encode_subset (e : Enumeration F) (x : V m) :
    (∃ a, e.catalog.encode a = x) ↔ Checks.Subset mem x (top m) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact (asSet a).property
  · intro h
    exact ⟨power m ⟨x,h⟩,
      congrArg Subtype.val ((power m).symm_apply_apply ⟨x,h⟩)⟩

theorem power_order (h : (sentence F).holds (mem (m := m))) :
    ∃ e : Enumeration F,
      IsWellOrder (Set (Points m)) e.listing.before ∧
      Nonempty (e.listing.before ≃r (LT.lt : Index m → _ → _)) ∧
      (∀ A : ZFSet.{0}, (Prefix.formula (Lookup.project F)).inV (Ideal.inputs (r m) A) ↔
        ∃ y : Set (Points m), ∀ z : ZFSet.{0}, z ∈ A ↔
          ∃ x : Set (Points m), e.listing.before x y ∧ (asSet x).val.val = z) ∧
      (∀ x y : V m,
        ((Catalog.positive false (Lookup.project F)).inClass (entry (top m) x y) ↔
          e.catalog.Compares x y) ∧
        ((Catalog.negative false (Lookup.project F)).inClass (entry (top m) x y) ↔
          ¬ e.catalog.Compares x y)) := by
  obtain ⟨e⟩ := ((enumeration_iff F).mp h).2
  refine ⟨e,e.listing.wellOrder,e.listing.orderType,e.catalog.good,?_⟩
  apply e.catalog.delta false
  intro x y
  rw [encode_subset,encode_subset]
  rfl

theorem ideal_definitions (h : (sentence F).holds (mem (m := m))) (x : V m) :
    ((Ideal.yes F).inClass (Ideal.inputs (top m) x) ↔
      Checks.Subset mem x (top m) ∧ ¬ IsStationary (view x)) ∧
    ((Ideal.no F).inClass (Ideal.inputs (top m) x) ↔
      ¬ (Checks.Subset mem x (top m) ∧ ¬ IsStationary (view x))) :=
  Ideal.delta_one F h x

end Continuum.FiniteHeight.Template
