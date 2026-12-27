import SingularParamSigns
noncomputable section
namespace Singular.Wide.Ordering
open Continuum Language Godel Ranks Syntax Cardinal Ordinal
open Param (Space Record)
variable {κ : Cardinal.{0}} {A : Z}

open Orders (Key args)
structure Good (inf : ℵ₀ ≤ κ) {X : Type 1} (e : X → Space κ) (lt : X → X → Prop)
    (seg : Existential Bool) (pos neg : Existential Key) : Prop where
  order : IsWellOrder X lt
  type : Nonempty (lt ≃r (LT.lt : (Order.succ κ).ord.ToType → _ → _))
  exact : ∀ S : Z, seg.inV (duoArgs κ.ord.toZFSet S) ↔
    ∃ y, ∀ z : Z, z ∈ S ↔ ∃ x, lt x y ∧ (e x).val = z
  compare : ∀ x y : Space κ, pos.inClass (args (Param.point inf) x y) ↔
    ∃ a b, e a = x ∧ e b = y ∧ lt a b
  reject : ∀ x y : Space κ, neg.inClass (args (Param.point inf) x y) ↔
    ¬ ∃ a b, e a = x ∧ e b = y ∧ lt a b

theorem proofFor (h : Canonical κ A) (b : Bool) :
    Good h.inf (encode b) (book h b).before (segments b) (comparison b true) (comparison b false) := by
  refine ⟨inferInstance,?_,good h b,yes h b,negative h b⟩
  exact (book h b).orderType

def Both (inf : ℵ₀ ≤ κ) :=
  (∃ lt, Good inf (id : Space κ → Space κ) lt (segments false) (comparison false true) (comparison false false)) ∧
  (∃ lt, Good inf (Subtype.val : Sub κ → Space κ) lt
    (segments true) (comparison true true) (comparison true false))


theorem bothOrders {inf : ℵ₀ ≤ κ} (h : Param.Holds inf) : Both inf := by
  obtain ⟨a,d⟩ := Param.obtains h
  have c : Canonical κ a := ⟨d,inf⟩
  exact ⟨⟨_,proofFor c false⟩,⟨_,proofFor c true⟩⟩

end Singular.Wide.Ordering
end
