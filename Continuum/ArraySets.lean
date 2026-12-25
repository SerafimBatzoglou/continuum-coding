import Continuum.SetPower
import Continuum.WitnessUnion

/-! # Splitting arrays as sets of ordinal tuples in the Boolean universe -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.A.ArrayName.Full
open Cardinal Set Value SmallName SmallName.Coordinates BooleanTest.Eval
open BooleanTest.Game (pick_at)
open BooleanTest.Truth (join)
open BooleanTest.Full (vertices colors)

variable {B : Set Mu} {P : Type} [Preorder P] {p q : P}

abbrev Rows (B : Set Mu) (P : Type) [Preorder P] := Kappa → ℕ → VertexSet B → Value P

def valid (L : ℕ → Value P) (f : Rows B P) : Value P :=
  (⨅ i, ⨅ l, (L l)ᶜ ⊔ ⨆ v, f i l v) ⊓
  ((⨅ i, ⨅ j, ⨅ l, ⨅ k, ⨅ v, ⨅ u,
    (L l ⊓ (L k ⊓ (f i l v ⊓ f j k u)))ᶜ ⊔ Value.const P (i = j ∧ l = k ↔ v = u)) ⊓
   (⨅ i, ⨅ j, ⨅ l, ⨅ v, ⨅ u, (L l ⊓ (f i l v ⊓ f j l u))ᶜ ⊔ Value.const P (v.1 = u.1)))

def realizes (z : ArrayName B P) (L : ℕ → Value P) (f : Rows B P) (w : ℕ → Mu → Value P)
    (Y : ℕ → Kappa → Value P) (ν : Mu) : Value P :=
  injection Y ⊓
    ((⨅ a, ⨆ i, ⨆ d, Y a i ⊓ (w a d ⊓ ⨅ l, (L l)ᶜ ⊔
        ⨆ v, f i l v ⊓ z v ν d)) ⊓
     (⨅ l, (L l)ᶜ ⊔ ⨅ δ : Iio ν, ⨆ y, ⨅ a, ⨆ i, ⨆ v,
        Y a i ⊓ (f i l v ⊓ z v δ y)))

def array (z : ArrayName B P) : Value P :=
  (⨅ v, ⨅ δ, ⨆ y, z v δ y) ⊓
  ((⨅ v, ⨅ δ, ⨅ x, ⨅ y, (z v δ x ⊓ z v δ y)ᶜ ⊔ Value.const P (x = y)) ⊓
   (⨅ v, ⨅ u, ⨅ _ : v ≠ u, ⨆ δ, ⨆ x, ⨆ y, Value.const P (x ≠ y) ⊓ (z v δ x ⊓ z u δ y)))

variable [Nonempty P]

def domain (P : Type) [Preorder P] [Nonempty P] (B : Set Mu) : Coordinates P (VertexSet B) :=
  let tags : Coordinates P B := ⟨fun j => (colors P).point j.val,
    fun {_ _ _} h => Subtype.ext ((colors P).apart h)⟩
  tags.prod (vertices P)

def challenge (z : ArrayName B P) (L : ℕ → Value P) (f : Rows B P) (w : ℕ → Mu → Value P) :=
  (valid L f ⊓ (⨅ a, ⨆ d, w a d))ᶜ ⊔
    (nat P).binary (vertices P) fun Y => ⨆ ν, realizes z L f w Y ν

def richSet (z : ArrayName B P) : Value P :=
  array z ⊓ ((nat P).existsRel fun L =>
    (vertices P).ternary (nat P) (domain P B) fun f =>
      (nat P).binary (colors P) fun w => (challenge z L f w)ᶜ)ᶜ

def assertion (B : Set Mu) (P : Type) [Preorder P] [Nonempty P] :=
  (domain P B).ternary (colors P) (colors P) richSet

theorem richSet_eq (z : ArrayName B P) :
    richSet z = array z ⊓ ⨅ L, ⨅ f, ⨅ w, challenge z L f w := by
  simp only [richSet,existsRel_eq,binary_eq,ternary_eq,compl_iSup,compl_compl]

theorem assertion_eq (B : Set Mu) (P : Type) [Preorder P] [Nonempty P] :
    assertion B P = ⨆ z : ArrayName B P, richSet z := ternary_eq ..

end Continuum.A.ArrayName.Full
end
