import SingularCompare
/-! The closed pair of conclusions. The comparison formulas are interpreted on
all of H² even in the power-set case. The segments are tested on all sets. -/
noncomputable section
namespace Singular.Orders
open Continuum Language Godel Ranks Syntax Cardinal Ordinal

structure Good {X : Type 1} (e : X → V) (lt : X → X → Prop)
    (seg : Existential Bool) (pos neg : Existential Key) : Prop where
  order : IsWellOrder X lt
  type : Nonempty (lt ≃r (LT.lt : (ℵ_ (ω+1) : Cardinal.{0}).ord.ToType → _ → _))
  exact : ∀ S : Z, seg.inV (duoArgs top.val S) ↔
    ∃ y, ∀ z : Z, z ∈ S ↔ ∃ x, lt x y ∧ (e x).val = z
  compare : ∀ x y : V, pos.inClass (args top x y) ↔
    ∃ a b, e a = x ∧ e b = y ∧ lt a b
  reject : ∀ x y : V, neg.inClass (args top x y) ↔
    ¬ ∃ a b, e a = x ∧ e b = y ∧ lt a b

theorem proofFor {A : V} (h : Canonical A) (b : Bool) :
    Good (encode b) (book h b).before (segments b) (comparison b true) (comparison b false) := by
  refine ⟨inferInstance,?_,good h b,yes h b,negative h b⟩
  rw [← succ_aleph]
  exact (book h b).orderType

def Both :=
  (∃ lt, Good (id : V → V) lt (segments false) (comparison false true) (comparison false false)) ∧
  (∃ lt, Good (Subtype.val : Subsets top → V) lt
    (segments true) (comparison true true) (comparison true false))

theorem bothOrders (h : (Recipe.sentence Rows.queries).holds (Rel (Height.At (ℵ_ (ω+1))))) : Both := by
  obtain ⟨_,A,s⟩ := Recipe.consequence Rows.queries h
  exact ⟨⟨_,proofFor (A := A) s false⟩,⟨_,proofFor (A := A) s true⟩⟩
end Singular.Orders

namespace Singular.SingularHeight
open Continuum Language Cardinal Ordinal SingularProduct Godel

def Consequences (φ : PiTwo Ask Reply) :=
  φ.holds (Rel (Height.At (ℵ_ (ω+1)))) →
    (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = ℵ_ (ω+1)) ∧ Orders.Both

theorem conclusions : Consequences tau :=
  fun h => ⟨implication h,Orders.bothOrders h⟩

theorem actual :
    Consequences tau ∧
    (Recipe.GroundL → Published → ∃ T : Trees, Forest T ∧ (∀ n i, (T n i).Normal) ∧
      Read.Catalogue Rows.queries T ∧ Realizes tau (Visible T)) :=
  ⟨conclusions,visible⟩

theorem overL :
    Consequences tau ∧ (InL → Published → Forceable tau) :=
  ⟨conclusions,combined.2⟩

theorem singular :
    ∃ φ : PiTwo Ask Reply, Consequences φ ∧ (InL → Published → Forceable φ) :=
  ⟨tau,overL⟩

end Singular.SingularHeight
end
