import SingularCatalogue
noncomputable section
namespace Singular
open Continuum Language Godel Cardinal Ordinal Ranks SingularProduct
open FiniteHeight (base)

def PowerL (κ : Cardinal.{0}) := ∀ x : Z, x ⊆ κ.ord.toZFSet → ClassOf ∅ x

theorem powerGCH {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (h : PowerL κ) :
    2 ^ κ = Order.succ κ := by
  let μ := Order.succ κ
  have big : ℵ₀ < μ := inf.trans_lt (Order.lt_succ _)
  let A := κ.ord.toZFSet
  let S := A.powerset
  have o := ZFSet.isOrdinal_toZFSet κ.ord
  have c : A.card = κ := (card_toZFSet _).trans (card_ord _)
  have small := (Height.at_succ inf _).mp (smallOrd inf o c.le)
  have all (x : Z) (m : x ⊆ A) : x ∈ site μ := by
    refine (site_eq big).mpr ⟨h _ m,(Height.at_succ inf _).mpr ?_⟩
    exact ZFSet.hereditarily_iff.mpr ⟨(ZFSet.card_mono m).trans c.le,fun _ v => small.mem (m v)⟩
  have code (j : Height.Idx S) : Listed big.le (Height.enum S j).val :=
    (Ranks.list_iff big.le _).mpr (all _ (ZFSet.mem_powerset.mp (Height.enum S j).property))
  unfold Listed at code
  choose f eq using code
  have inj : Function.Injective f := by
    intro j k e
    exact (Height.enum S).injective (Subtype.ext
      ((eq j).symm.trans ((congrArg _ e).trans (eq k))))
  have bound : S.card ≤ μ := (mk_le_of_injective inj).trans_eq (mk_ord_toType _)
  rw [show S = A.powerset from rfl,ZFSet.card_powerset,c] at bound
  exact le_antisymm bound (Order.succ_le_iff.mpr (cantor κ))

theorem allPowerL (h : Recipe.GroundL) {κ : Cardinal.{0}} (le : κ ≤ K) : PowerL κ :=
  fun _ m => h _ (sub m (ordinal_small _ ((card_ord _).le.trans le)))

theorem groundArithmetic (h : Recipe.GroundL) : Arithmetic := by
  intro i
  rw [← FiniteHeight.succ]
  exact powerGCH (aleph0_le_aleph _) (allPowerL h (aleph_le_aleph.mpr (natCast_lt_omega0 _).le))

theorem atLimit (h : Recipe.GroundL) : 2 ^ K = Order.succ K :=
  powerGCH (aleph0_le_aleph _) (allPowerL h le_rfl)

end Singular
end
