import OmegaAD.ProductSyntax

/-! The two actual Lévy Π₁ predicates, with arbitrary-set and Boolean
semantics. No parameters for ordinals other than the height or for tables
occur in either formula. -/
noncomputable section
open scoped Flypitch bSet
namespace OmegaAD
open Continuum Logic Language Forcing Value SmallName Cardinal

def formula (on : Bool) : PiOne := Logic.definition treeSyntax on

theorem six : Fintype.card Aux = 6 := by decide

theorem inV (on : Bool) (X : ZFSet.{0}) :
    (∀ u : Aux → ZFSet.{0}, (formula on).body.eval (· ∈ ·)
      (fill (ℵ₁ : Cardinal.{0}).ord.toZFSet X u)) ↔
      (∀ z ∈ X, z ∈ (ℵ₁ : Cardinal.{0}).ord.toZFSet) ∧
      (familyValue (valid Tree.tests) on (Literal.trace X)).atCond () :=
  Logic.literal treeSyntax on X

variable {P : Type} [Preorder P] [Nonempty P]

theorem boolean_any (on : Bool) (X : Obj P) :
    (formula on).truth (ground P height) X =
      (X ⊆ᴮ ground P height) ⊓ familyValue (valid Tree.tests) on ((Boolean.pts P).trace X) := by
  rw [formula,Logic.definition,Certificate.formula,Boolean.truth_at,Certificate.shares]
  rw [show applyClause (P := P) (verify Tree.tests) = valid Tree.tests
      from funext (verify_eq Tree.tests)]

def members (on : Bool) (A : Forcing.Name P) :=
  (formula on).truth (ground P height) ((Boolean.pts P).write A)

theorem identified (on : Bool) :
    members (P := P) on = familyValue (valid Tree.tests) on :=
  funext (Logic.boolean treeSyntax on)

def Conclusions (P : Type) [Preorder P] [Nonempty P] : Prop :=
  (∀ on, AD (members (P := P) on) = ⊤ ∧ Full (members (P := P) on)) ∧
    AllStat (members (P := P) true) = ⊤

theorem reduction (r : Result (valid (P := P) Tree.tests)) : Conclusions P := by
  unfold Conclusions
  rw [show (members (P := P)) = familyValue (valid Tree.tests) from funext identified]
  exact r

end OmegaAD
