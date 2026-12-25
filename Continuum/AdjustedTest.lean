import Continuum.CombinedAdjustment

/-! # The key test on the actual second uncountable cardinal -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V : Type} [Preorder P] [Preorder R] {p q : P}
  {a : A (V × Mu)} {s : Set V} {z w : V → Mu → Mu}
  {x y u : V}

variable {m : ℕ} {t : Rows m P} {π : Projection P (A Data)} {v : Vertices} {i j : Mu}

open SmallName Test Language Source Presentation Presented


abbrev Domain := Index (height 2)

def edgesAt (x : Domain → Real P) (δ : Mu) (a b c : Domain) :=
  BooleanTest.low (columns (x a) (x b) (x c)) δ

def CopyName (u : Seq) (F : PermutationAt p) (low : Domain → Domain → Domain → Value P)
    (color : Domain → Mu → Value P) (r : P) : Prop :=
  ∃ (v : Mu) (f : ℕ → Domain → Value P),
    (∀ a q, q ≤ r → Live u F a q → (⨆ i, f a i).atCond q) ∧
    (∀ a i q, q ≤ r → (f a i).atCond q → (color i v).atCond q) ∧
    (∀ a b i k q, q ≤ r → (f a i).atCond q → (f b k).atCond q → (a = b ↔ i = k)) ∧
    ∀ a b c i j k q, q ≤ r → Linked u F a b c q →
      (f a i).atCond q → (f b j).atCond q → (f c k).atCond q → (low i j k).atCond q

def WitnessAt (j : Mu) (x : Domain → Real P) (p : P) : Prop :=
  ∃ F : PermutationAt p, ∀ δ : Mu, ∀ q ≤ p, ∃ r ≤ q, ∃ c, FunctionAt c r ∧
    ∀ s ≤ r, ¬ CopyName (Tags.rep j) F (edgesAt x δ) c s

def test (P : Type) [Preorder P] (i : Mu) : Value P :=
  Value.close fun q => ∃ x, WitnessAt i x q

theorem test_at : (test P i).atCond p ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ x, WitnessAt i x r := Iff.rfl

abbrev Initial (δ : Mu) := Iio δ → Mu

def cutAt (δ : Mu) (z : V → Mu → Mu) (v : V) : Initial δ := fun j => z v j.val

def shade : Index (height 1) ↪ Mu :=
  index.trans FiniteHeight.Tower.Syntax.mu.toEmbedding

theorem palette (b : Basis P m 0) (δ : Mu) : Nonempty (Hits P (height 1) (Initial δ)) := by
  refine b.collapsed 1 (by omega) _ ?_
  unfold Initial
  have : Countable (Iio δ) := mu_initial δ
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right mu_le).trans
    ((power_le_power_left (aleph0_pos.trans_le (infinite 1)).ne' mk_le_aleph0).trans_eq
      (power_width (Nat.lt_succ_self 0)))

end Continuum.Preparation.Batch.Arrays
end
