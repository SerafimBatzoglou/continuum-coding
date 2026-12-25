import Continuum.TracePreservation
import Continuum.JointTop

/-! # The table followed by the new family in one order before the branch selection -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing
variable {β θ ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {A : Arithmetic θ ρ} {Z : I → Stem ρ → Value P}

namespace Preselection

abbrev Order (B : Arithmetic β θ) (d : Table.Address θ → Value P) (I : Type) :=
  Table.Step d × J B I

variable (B : Arithmetic β θ) (d : Table.Address θ → Value P) (I : Type)

def prior : Projection (Order B d I) P where
  proj x := x.1.first
  mono _ _ h := h.1.1
  lift x p l := ⟨(x.1.move p l,x.2),⟨x.1.move_le p l,le_rfl⟩,le_rfl⟩

def traces : TraceRule θ (prior B d I) (Table.Address θ ⊕ I) :=
  (table_rule B).compose (tree_rule B I _) B.high.unct.le _ (fun _ => rfl)

theorem over : (prior B d I).ClosedOver θ :=
  Projection.ClosedOver.comp (π := Table.Step.prior d) (table_over B.high)
    (Projection.left_closed _ J.closed) (fun _ => rfl)

theorem knaster : (prior B d I).OverKnaster (_root_.Order.succ θ) :=
  Projection.OverKnaster.comp (π := Table.Step.prior d) (over_table d B)
    (Projection.left_knaster _ J.knaster) (fun _ => rfl)

theorem size (le : θ ≤ κ) (eq : _root_.Order.succ κ = μ) (pow : μ ^ κ = μ)
    (small : #P ≤ μ) (many : #I ≤ μ) : #(Order B d I) ≤ μ :=
  Iteration.ListName.prod (B.high.unct.le.trans (le.trans ((_root_.Order.le_succ _).trans_eq eq)))
    (Table.Step.size B.high le eq pow small) (trees B le eq pow many)

theorem two_families {I : Type} {Z : I → Stem ρ → Value P}
    (h : TreesAt A Z) (cl : ShortClosed ρ P) :
    ShortClosed θ (Order B d I) ∧ (prior B d I).QuotientCC ρ ∧
    TreesAt A (pullTrees (prior B d I) Z) ∧ TreesAt B (plantNames (Table.Step d) B I) := by
  have low := Batch.shorter A.lt.le cl
  have step := (over B d I).closed low
  have k : (prior B d I).OverKnaster ρ := A.eq ▸ knaster B d I
  exact ⟨step,Projection.OverKnaster.quotient k A.high cl,
    h.lift_traces cl B.high step (traces B d I),
    plant_after (Table.Step.closed B.high low) B I⟩
end Preselection



namespace Preselection
open FiniteHeight (base)
open FiniteHeight.Tower.Eval (Cells)
variable {m i : ℕ}
    (B : Arithmetic β (base i)) (Y : Cells (i+1) P) (I : Type)

def current : Cells i (Order B (lowerName Y) I) :=
  pullCells (Projection.left _ _) (Table.Step.written (lowerName Y))

theorem decodes : Table.Decodes (current B Y I) (lowerName (pullCells (prior B (lowerName Y) I) Y)) := by
  rw [lower_lift]
  exact (Table.Step.decodes B.high (lowerName Y)).lift (Projection.left _ _)

theorem read_after (π : Projection R (Order B (lowerName Y) I))
    (cl : StationaryName.ClosurePoints (base i) R) (r : R) :
    FiniteHeight.Tower.Eval.step (pullCells π (current B Y I))
      (pullCells π (pullCells (prior B (lowerName Y) I) Y)) r := by
  apply lower_read _ B.high cl
  rw [lower_lift]
  exact (decodes B Y I).lift π

end Preselection

end Continuum.Preparation
end
