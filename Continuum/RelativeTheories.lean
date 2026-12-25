import Continuum.PowerSegments

/-! # The three theories of Corollary 11, with arbitrary segment definitions

In the two-valued ground the order assertion allows any well-order and
any existential formula. In a Boolean extension its cardinal argument
must satisfy the internal definition of the indicated finite aleph.
-/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Relative
open Cardinal Language SmallName SmallName.Internal Value bSet Fol
open Preparation StationaryName Large
open Values (Jech32 Jech615)
open Template Raised Raised.ListAt

variable {P : Type} [Preorder P] [Nonempty P] {m n : ℕ}

def HasLarge := ∃ δ, Supercompact δ

def GoodPower (m : ℕ) :=
  ∃ (lt : Set (Points m) → Set (Points m) → Prop) (φ : Existential Bool),
    IsWellOrder _ lt ∧ ∀ A : ZFSet.{0}, φ.inV (Ideal.inputs (r m) A) ↔
      ∃ y, ∀ z : ZFSet.{0}, z ∈ A ↔ ∃ x, lt x y ∧ (asSet x).val.val = z

def GoodHereditary (m : ℕ) :=
  ∃ (lt : V m → V m → Prop) (φ : Existential Bool),
    IsWellOrder _ lt ∧ ∀ A : ZFSet.{0}, φ.inV (Ideal.inputs (r m) A) ↔
      ∃ y, ∀ z : ZFSet.{0}, z ∈ A ↔ ∃ x, lt x y ∧ x.val = z

def Satisfies (h : 3 ≤ n+2) :=
  (Unified.sigma (n+2) h).holds (Rel (Height.At (base (n+2))))

theorem third_second (h : 3 ≤ n+2) (hyp : HasLarge ∧ Satisfies h) :
    (HasLarge ∧ GoodPower (n+1)) ∧ GoodHereditary (n+1) := by
  obtain ⟨⟨lt,a⟩,b,_⟩ := Unified.consequences h hyp.2
  exact ⟨⟨hyp.1,lt,_,a.order,a.good⟩,Unified.before h,_,b.order,b.good⟩

def assertion (h : 3 ≤ n+2) : sentence L_ZFC :=
  overH (n+1) (Unified.sigma (n+2) h)

def LargeIn (P : Type) [Preorder P] [Nonempty P] := ∃ δ, SupercompactAfter δ P

/-- A fixed formula and one graph. The ordinal is computed internally. -/
def GoodIn (m : ℕ) (P : Type) [Preorder P] [Nonempty P] :=
  ∃ (K E : Obj P) (φ : Existential Bool),
    evalF (P := P) (DVec.cons K DVec.nil) (level m 0) = ⊤ ∧ PowerOrder K E φ

theorem good_in {h : 3 ≤ n+2} (c : Conclusions h P) : GoodIn (n+1) P := by
  obtain ⟨E,e⟩ := power_order (fun p => (c.orders p).1)
  refine ⟨topSet P (n+1),E,_,?_,e⟩
  rw [c.levels.identify (by omega)]
  exact top_unique fun p _ => eq_refl _ p

/-- The forcing part of the consistency argument. The third and second
assertions hold in the very same nontrivial Boolean model of ZFC. -/
theorem extension (h : 3 ≤ n+2) (cb : Jech32) (mc : Jech615)
    (rule : Batch.Fact3Over) (club : Jech113aOver)
    (r : Fact3) (a : Inamdar23) (b : Inamdar29) (hyp : HasLarge) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Nontrivial (Value P) ∧
      all_forced_in ⊤ (_root_.V (Value P)) ZFC ∧ LargeIn P ∧
      boolean_realize_sentence (_root_.V (Value P)) (assertion h) = ⊤ ∧ GoodIn (n+1) P := by
  obtain ⟨P,_,_,c⟩ := force_all h cb mc rule club
  obtain ⟨δ,d⟩ := hyp
  exact ⟨P,_,_,inferInstance,models P,⟨δ,(c.large r a b δ d).2⟩,c.sigma,good_in c⟩

end Continuum.FiniteHeight.Relative
end
