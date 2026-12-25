import Continuum.BooleanReals
import Flypitch4.Zfc

/-! # The terminal Cohen obstruction with a proof-theoretic upper bound -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

namespace Internal
variable {a b : Ordinal.{0}}
open Fol
variable {n : ℕ}

variable {U E I : Type} [Fintype U] [Fintype E] {φ : PiTwo U E} {m t : ℕ}

/-- A proof in the indicated first-order calculus that satisfaction bounds the continuum
excludes every last Cohen product on at least the indicated number of coordinates. -/
theorem terminal (large : aleph m ≤ #I) (p : Cohen.AddReals I)
    (pr : ZFC ⊢ₛ' (bd_imp (overH m φ) (atMost t) : sentence L_ZFC)) :
    ¬ forcedAt p (overH m φ) := by
  intro h
  let J := I ⊕ Index (Order.succ (aleph t))
  let e : I ↪ J := ⟨Sum.inl,Sum.inl_injective⟩
  have more : aleph t < #J := by
    rw [← Order.succ_le_iff]
    exact (mk_ord_toType _).symm.le.trans (mk_le_of_injective
      (show Function.Injective (Sum.inr : Index (Order.succ (aleph t)) → J) from
        Sum.inr_injective))
  exact more.not_ge (many _ (modus pr (cohen large e h)))

theorem no_last_product (n : ℕ) (large : aleph (n : Ordinal) ≤ #I) (p : Cohen.AddReals I)
    (pr : ZFC ⊢ₛ' (bd_imp (overH n φ) (atMost (n+1)) : sentence L_ZFC)) :
    ¬ forcedAt p (overH n φ) :=
  terminal large p pr

end Internal

end Continuum.SmallName
end
