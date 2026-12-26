import VerificationPilot
import CardinalProof
import ClubProof
import CollapseProof
import Continuum.MembershipPlateau

/-! # Theorem A, including the special case of Question 5.3

The compiler chooses the formula solely from n and the proof of its lower
bound. The same syntax occurs in the ordinary hereditary universe and
in the closed statement interpreted in the forcing algebra.
-/
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.TheoremA
open Cardinal Language Tower SmallName SmallName.Internal Fol

/-- The original pair of conclusions with every background argument supplied. -/
theorem verified (n : ℕ) (h : 3 ≤ n) :
    ((Executable.generate n h).holds (Rel (Height.At (base n))) →
      ∀ j < n, (2 ^ ℵ_ (j : Ordinal.{0}) : Cardinal.{0}) = ℵ_ (n : Ordinal.{0})) ∧
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
      boolean_realize_sentence (_root_.V (Value R))
        (overH (n-1) (Executable.generate n h)) = ⊤ ∧
      ∀ j < n, boolean_realize_sentence (_root_.V (Value R)) (powerEq j n) = ⊤ :=
  Raised.generated n h Values.CantorBernstein.result Values.CollapseProof.result
    Preparation.Batch.CardinalProof.result StationaryName.ClubProof.result

theorem actualH (n : ℕ) (h : 3 ≤ n) :
    (Executable.generate n h).relative.eval belongs (fun _ => Unified.universeSet (n-1)) ↔
    (Executable.generate n h).holds (Rel (Height.At (base n))) := by
  rw [Executable.generate_eq]
  exact Unified.satisfaction n h

theorem blockSizes (n : ℕ) (h : 3 ≤ n) :
    Fintype.card (Template.U (n - 2 + 1)) = 2 * n + 8 ∧ Fintype.card Template.Reply = 9 := by
  have h₁ : Fintype.card Template.Ask = 9 := by decide
  have h₂ : Fintype.card Template.Reply = 9 := by decide
  refine ⟨?_, h₂⟩
  simp only [Template.U, Fintype.card_sum, Fintype.card_fin, h₁]
  omega

/-- A single witness, with a nontrivial Boolean algebra satisfying ZFC.
The formula in the antecedent ranges over the actual set of hereditary size
less than aleph n. The power equalities in the conclusion are internal. -/
theorem explicitModel (n : ℕ) (h : 3 ≤ n) :
    ∃ σ : PiTwo (Template.U (n-2+1)) Template.Reply,
      σ = Executable.generate n h ∧
      (σ.relative.eval belongs (fun _ => Unified.universeSet (n-1)) →
        ∀ j < n, (2 ^ ℵ_ (j : Ordinal.{0}) : Cardinal.{0}) = ℵ_ (n : Ordinal.{0})) ∧
      ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
        (⊥ : Value R) < ⊤ ∧ all_forced_in ⊤ (_root_.V (Value R)) ZFC ∧
        boolean_realize_sentence (_root_.V (Value R)) (overH (n-1) σ) = ⊤ ∧
        ∀ j < n, boolean_realize_sentence (_root_.V (Value R)) (powerEq j n) = ⊤ := by
  obtain ⟨imp,R,ord,ne,sat,powers⟩ := verified n h
  exact ⟨_,rfl,fun t => imp ((actualH n h).mp t),R,ord,ne,bot_lt_top,models R,sat,powers⟩

/-- Asperó–Schindler 5.3. No numerical, set, tree or large-cardinal input. -/
theorem question53 :
    ∃ σ : PiTwo (Template.U 2) Template.Reply,
      (σ.holds (Rel (Height.At (ℵ_ 3))) → (2 ^ ℵ₀ : Cardinal.{0}) = ℵ_ 3) ∧
      ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
        (⊥ : Value R) < ⊤ ∧ all_forced_in ⊤ (_root_.V (Value R)) ZFC ∧
        boolean_realize_sentence (_root_.V (Value R)) (overH 2 σ) = ⊤ ∧
        boolean_realize_sentence (_root_.V (Value R)) (powerEq 0 3) = ⊤ := by
  obtain ⟨imp,R,ord,ne,sat,powers⟩ := verified 3 le_rfl
  refine ⟨Executable.generate 3 le_rfl,?_,R,ord,ne,bot_lt_top,models R,sat,powers 0 (by decide)⟩
  intro s
  simpa only [Nat.cast_zero,Nat.cast_ofNat,aleph_zero] using imp s 0 (by decide)

end Continuum.FiniteHeight.TheoremA
