import Continuum.NamedSelection

/-! # One complete three-step descent in the ground universe -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

namespace Descent

open FiniteHeight (mono succ)
variable {β : Cardinal.{0}} (l : i+1 ≤ m) (B : Arithmetic β (base i))
    (X : Cells (i+1) P) (U : Stems m (i+1) P)
    {H : Arithmetic (base i) (base (i+1))}

theorem size (high : 2 ^ base m = base (m+1)) (sz : #P ≤ base (m+1))
    (H : Arithmetic (base i) (base (i+1))) :
    #(Order l B X U) ≤ base (m+1) :=
  PickOrder.size H (mono l) (succ m) (large_power high)
    (Preselection.size B _ _ (mono (Nat.le_of_succ_le l)) (succ m) (large_power high) sz
      (mk_ord_toType _).le) (mk_ord_toType _).le

theorem steps (t : TreesAt H U) (cl : ShortClosed (base (i+1)) P) :
    (prior l B X U).ClosedOver (base i) ∧ ShortClosed (base i) (Order l B X U) ∧
    (prior l B X U).QuotientCC (base (i+1)) ∧ TreesAt B (current l B X U) := by
  obtain ⟨c,_,_,w⟩ := Preselection.two_families B (lowerName X) t cl
  have over : (first l B X U).ClosedOver (base i) := PickOrder.over t B.high c
  exact ⟨Projection.ClosedOver.comp (Preselection.over B (lowerName X) _) over (fun _ => rfl),
    over.closed c,PickOrder.quotient t cl (Preselection.traces B _ _),w.lift_closed c over⟩

theorem pattern (t : TreesAt H U) (cl : ShortClosed (base (i+1)) P) (j) :
    pathValue (relation H (pullTrees (prior l B X U) U j)) =
      selection (Nat.le_of_succ_le l) B (current l B X U) j := by
  unfold current
  rw [selection_lift]
  exact PickOrder.exact t cl (Preselection.traces B _ _) _ j

theorem spare (t : TreesAt H U) (cl : ShortClosed (base (i+1)) P)
    (j) (p : Order l B X U)
    (n : (selection (Nat.le_of_succ_le l) B (current l B X U) j)ᶜ.atCond p) :
    StemCC (pullTrees (prior l B X U) U j) p := by
  unfold current at n
  rw [selection_lift] at n
  apply PickOrder.unused t cl (Preselection.traces B _ _)
  have eq := Table.pull_lit (first l B X U)
    (selection (Nat.le_of_succ_le l) B (trees B X m) j) false
  rw [← show pull _ _ = (_ : Value (Order l B X U))ᶜ from eq] at n
  exact n

end Descent

end Continuum.Preparation
end
