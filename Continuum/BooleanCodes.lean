module

public import Continuum.BooleanColumns

/-! # Boolean codes for countable ordinals and the low-edge test -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

variable {p : P}

/-- A possibly new embedding of the checked ordinal into the natural numbers,
given by the Boolean values of its graph. -/
def CodesAt (r : ℕ → Value P) (i : Mu) (p : P) : Prop :=
  ∃ f : Domain i → ℕ → Value P,
    (∀ x, (⨆ a, f x a).atCond p) ∧
    (∀ x y a b, ∀ q ≤ p, (f x a).atCond q → (f y b).atCond q → (x = y ↔ a = b)) ∧
    (∀ a, ∀ q ≤ p, (r (2*a)).atCond q ↔ (⨆ x, f x a).atCond q) ∧
    ∀ a b, ∀ q ≤ p, (r (2 * Cantor.pair a b + 1)).atCond q ↔
      (⨆ x, ⨆ y, f x a ⊓ (f y b ⊓ Value.const P (x < y))).atCond q

theorem ground_codes {r : RealCode} {i : Mu} (h : Codes r i) (p : P) :
    CodesAt (fun m => Value.const P (m ∈ r)) i p := by
  obtain ⟨f,dom,rel⟩ := h
  refine ⟨fun x a => Value.const P (f x = a),?_,?_,?_,?_⟩
  · intro x
    exact (some_at ..).mpr fun q _ => ⟨q,le_rfl,f x,rfl⟩
  · intro x y a b _ _ hx hy
    change f x = a at hx
    change f y = b at hy
    rw [← hx,← hy,EmbeddingLike.apply_eq_iff_eq]
  · intro a q _
    rw [some_at]
    refine (dom a).trans ⟨fun e t _ => ⟨t,le_rfl,e⟩,?_⟩
    intro e
    exact (e q le_rfl).choose_spec.2
  · intro a b q _
    rw [some_at]
    apply (rel a b).trans
    constructor
    · rintro ⟨x,y,hx,hy,lt⟩ t _
      exact ⟨t,le_rfl,x,(some_at ..).mpr fun u _ => ⟨u,le_rfl,y,hx,hy,lt⟩⟩
    · intro e
      obtain ⟨s,_,x,ex⟩ := e q le_rfl
      obtain ⟨_,_,y,hx,hy,lt⟩ := (some_at ..).mp ex s le_rfl
      exact ⟨x,y,hx,hy,lt⟩

def low (r : ℕ → Value P) (δ : Mu) : Value P :=
  (close fun q => ∃ i, δ ≤ i ∧ CodesAt r i q)ᶜ

theorem low_lt {i δ : Mu} {r : RealCode} (h : Codes r i)
    (force : (low (fun m => Value.const P (m ∈ r)) δ).atCond p) : i < δ :=
  lt_of_not_ge fun le => force p le_rfl fun q _ => ⟨q,le_rfl,i,le,ground_codes h q⟩

def edges (x : Kappa → Real P) (δ : Mu) (a b c : Kappa) :=
  low (columns (x a) (x b) (x c)) δ

end Continuum.BooleanTest
end
