import SingularAdaptAnswer
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Cardinal Language SmallName Internal Fol Preparation
open Sentence (Quiz Out sigma)

variable {P : Type} [Preorder P] [Nonempty P]

def Heights (P : Type) [Preorder P] [Nonempty P] :=
  (∀ n, Preserved P (level (n+1))) ∧
  (∀ n (x : Obj P), ordinalValue x ⊓ Internal.small x (ground P (level n).ord) =
    x ∈ᴮ ground P (level (n+1)).ord) ∧
  (∀ k : Obj P, evalF (P := P) (DVec.cons k DVec.nil) Bound.limit = k =ᴮ ground P top.ord) ∧
  Preserved P top

def Witness (φ : PiTwo Quiz Out) (P : Type) [Preorder P] [Nonempty P] :=
  Correct top P ∧ Heights P ∧
    truth φ.relative (fun _ => SmallName.domain top P) = ⊤ ∧
    boolean_realize_sentence (_root_.V (Value P)) (Sentence.close φ) = ⊤

theorem realize (A : Built top book P) : Witness sigma P := by
  have h := Apply.overH A A.exact
  exact ⟨A.correct,⟨A.bounds.preserve,A.bounds.inside,limitEq A.bounds,Apply.kept A.bounds⟩,
    h,(close_eq A.bounds sigma).trans h⟩

theorem arbitrary :
    ∃ (P : Type) (_ord : Preorder P) (_ne : Nonempty P), Witness sigma P := by
  obtain ⟨R,o,n,⟨A⟩,_⟩ := actual room.le book
  exact ⟨R,o,n,realize A⟩

theorem result :
    (sigma.holds (Rel (Height.At (Order.succ K))) →
       ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = Order.succ K) ∧
    (∃ (P : Type) (_ord : Preorder P) (_ne : Nonempty P), Witness sigma P) ∧
    ((2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ → 2 ^ K = Order.succ K →
      ∃ (R : Type) (_ord : Preorder R) (_ne : Nonempty R), Sentence.Witness sigma R) :=
  ⟨Sentence.result.1,arbitrary,Sentence.result.2⟩

end Singular.Signal.Adapt
end
