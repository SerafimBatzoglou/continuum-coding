import SingularCheckpoint
import SingularBound
/-! Current reduction. The two remaining premises have explicit types
and are printed in the audit. No existence claim is made here. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Transfer
open Continuum Language SmallName Internal Value Cardinal Ordinal Read Shared SingularProduct
variable {T : Trees} {Q : Queries}

theorem boolean (R : Matrix Slot) [Nonempty (Visible T)] (c : Catalogue Q T) (pr : Properties T)
    (cov : Coverage R T) :
    Fol.boolean_realize_sentence (_root_.V (Value (Visible T))) (Bound.closed (tau Q R)) = ⊤ := by
  rw [Bound.closedEq (levelsVisible pr) (collectVisible pr)]
  exact overH R c pr cov

theorem reduction (h : Arithmetic) (atK : 2 ^ K = Order.succ K)
    (g : Forest T) (norm : ∀ n i, (T n i).Normal) (c : Catalogue Q T)
    (cov : ∀ [Nonempty (Visible T)], Coverage receipt T) :
    ((tau Q receipt).holds (Rel (Height.At (ℵ_ (ω+1)))) →
      ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = ℵ_ (ω+1)) ∧
    ∃ _inst : Nonempty (Visible T), #(Visible T) ≤ ℵ_ (ω+1) ∧
    (⊥ : Value (Visible T)) < ⊤ ∧ Fol.all_forced_in ⊤ (_root_.V (Value (Visible T))) ZFC ∧
    ExactPreservation (Visible T) ∧
    (∀ (x : Obj (Visible T)) (p : Visible T),
      (x ∈ᴮ SmallName.domain K (Visible T)).atCond p ↔ HereditaryAt K x p) ∧
    Fol.boolean_realize_sentence (_root_.V (Value (Visible T))) (Bound.closed (tau Q receipt)) = ⊤ := by
  have pr := forForest h atK g norm
  obtain ⟨ne,nt,zfc,all⟩ := exactModel pr
  exact ⟨Shared.plateau Q,ne,pr.2.1,nt,zfc,all,exactDomain pr,boolean receipt c pr cov⟩

end Singular.Transfer
end
