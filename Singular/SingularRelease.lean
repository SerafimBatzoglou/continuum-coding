import SingularReleaseClosed
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Release
open Continuum Cardinal Language SmallName Internal Preparation
open Sentence (sigma Quiz Out)

def Preserving (φ : PiTwo Quiz Out) :=
  ∃ (P : Type) (_ord : Preorder P) (_ne : Nonempty P), Sentence.Witness φ P ∧ Scheme P

def Adjusted (φ : PiTwo Quiz Out) :=
  ∃ (P : Type) (_ord : Preorder P) (_ne : Nonempty P), Adapt.Witness φ P ∧ Scheme P

def Consequence (φ : PiTwo Quiz Out) :=
  φ.holds (Rel (Height.At (Order.succ K))) →
    ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = Order.succ K

theorem fromArithmetic (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (g : 2 ^ K = Order.succ K) :
    Preserving sigma := by
  obtain ⟨P,o,n,w⟩ := Sentence.result.2 ch g
  exact ⟨P,o,n,w,originalScheme w⟩

theorem necessary {φ : PiTwo Quiz Out} (h : Preserving φ) : 2 ^ K = Order.succ K := by
  obtain ⟨P,o,n,⟨_,⟨_,_,_,pr⟩,_,pow,_,_⟩,_⟩ := h
  have upper := (pow K (aleph0_le_aleph _) le_rfl).1
  apply le_antisymm _ (Order.succ_le_iff.mpr (cantor K))
  exact Obstructions.persistence (ν := K) (p := Classical.choice n) (pr.1 _) (by
    rw [upper]
    trivial)

theorem criterion (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    Preserving sigma ↔ 2 ^ K = Order.succ K :=
  ⟨necessary,fromArithmetic ch⟩

theorem localPower (l : PowerL K) : Preserving sigma := by
  have r : PowerL ℵ₀ := by
    intro x h
    apply l
    exact fun _ m => Ordinal.toZFSet_subset_toZFSet_iff.mpr
      (ord_le_ord.mpr (aleph0_le_aleph _)) (h m)
  exact fromArithmetic ((powerGCH le_rfl r).trans succ_aleph0) (powerGCH (aleph0_le_aleph _) l)

theorem overL : Consequence sigma ∧ (SingularHeight.InL → Preserving sigma) :=
  ⟨Sentence.result.1,fun L => localPower (fun x _ => L x)⟩

theorem anyGround : Adjusted sigma := by
  obtain ⟨P,o,n,w⟩ := Adapt.arbitrary
  exact ⟨P,o,n,w,adjustedScheme w⟩

theorem joint :
    Consequence sigma ∧ Adjusted sigma ∧
    (PowerL K → Preserving sigma) ∧ (SingularHeight.InL → Preserving sigma) ∧
    ((2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ → (Preserving sigma ↔ 2 ^ K = Order.succ K)) :=
  ⟨overL.1,anyGround,localPower,overL.2,criterion⟩

theorem existence :
    ∃ φ : PiTwo Quiz Out, Consequence φ ∧ Adjusted φ ∧
      (PowerL K → Preserving φ) ∧ (SingularHeight.InL → Preserving φ) ∧
      ((2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ → (Preserving φ ↔ 2 ^ K = Order.succ K)) :=
  ⟨sigma,joint⟩

end Singular.Signal.Release
end
