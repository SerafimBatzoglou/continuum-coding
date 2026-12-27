import SingularWideLimits
noncomputable section
namespace Singular.Wide
open Continuum Cardinal SingularProduct.Moving

theorem powersetGround (j : Inner.Jech) :
    (∀ κ : Cardinal.{0}, ∀ inf : ℵ₀ ≤ κ, Param.Conclusions inf) ∧
    (∀ κ : Cardinal.{0}, PowerL κ → ∀ s : κ.IsSingular, κ.ord.cof = ℵ₀ →
      Published κ → BooleanOrders.Available κ s) :=
  ⟨BooleanOrders.uniformLocal.1,fun κ p s c =>
    BooleanOrders.uniformLocal.2 κ
      (LocalGround.ofPower j (c.symm.trans_lt s.cof_ord_lt).le p) s c⟩

theorem localExtension (j : Inner.Jech) :
    (First.Holds K →
      (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = Order.succ K) ∧
      Ordering.Both (aleph0_le_aleph Ordinal.omega0)) ∧
    (PowerL K → Published K → ∀ P : Type, ∀ _ord : Preorder P, ∀ _ne : Nonempty P,
      #P < K → First.Over K isSingular_aleph_omega0 P) :=
  ⟨First.fixed.1,fun h d P _ _ sm =>
    First.over (LocalGround.ofPower j (aleph0_le_aleph _) h)
      isSingular_aleph_omega0 First.fixedCof d sm (First.fixedLimit P)⟩

end Singular.Wide
end
