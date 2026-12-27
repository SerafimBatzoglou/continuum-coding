import SingularMovingTrees
/-! The variable construction uses constructibility only at the indicated height. -/
noncomputable section
namespace Singular
open Continuum Godel Cardinal Ordinal
variable {κ μ : Cardinal.{0}}

def LocalGround (κ : Cardinal.{0}) :=
  ∀ x : Z, Height.At (Order.succ κ) x → ClassOf ∅ x

theorem LocalGround.ofL (h : SingularHeight.InL) : LocalGround κ := fun x _ => h x

theorem LocalGround.ofPower (j : Inner.Jech) (i : ℵ₀ ≤ κ) (h : PowerL κ) : LocalGround κ :=
  fun _ m => Inner.localH j i h m

theorem LocalGround.below (L : LocalGround κ) (l : μ ≤ κ) (x : Z)
    (h : Height.At μ x) : ClassOf ∅ x :=
  L x (Height.mono (l.trans (Order.le_succ _)) h)

theorem LocalGround.power (L : LocalGround κ) (i : ℵ₀ ≤ μ) (l : μ ≤ κ) : PowerL μ := by
  intro x a
  have c : μ.ord.toZFSet.card = μ := (card_toZFSet _).trans (card_ord _)
  have h := (Height.at_succ i _).mp (smallOrd i (ZFSet.isOrdinal_toZFSet _) c.le)
  apply L
  apply Height.mono (Order.succ_le_succ l)
  apply (Height.at_succ i _).mpr
  exact ZFSet.hereditarily_iff.mpr ⟨(ZFSet.card_mono a).trans c.le,fun _ v => h.mem (a v)⟩

end Singular
end
