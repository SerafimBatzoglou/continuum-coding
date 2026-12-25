import Continuum.SplitBeforeSelection

/-! # All heights through the first forcing of the prescription -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}

abbrev Addresses := Points 1 × Kappa
abbrev ArrayOrder := A (Addresses × Mu)

theorem vertex_size : #Addresses ≤ ℵ_ 2 :=
  Size.prod ((mk_ord_toType _).le.trans (mono (show 1 ≤ 2 by omega))) (mk_ord_toType _).le

theorem array_size (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : #ArrayOrder ≤ ℵ_ 2 :=
  Size.countable_forcing ch (Size.prod vertex_size ((mk_ord_toType _).le.trans Size.aleph12))

theorem array_closed : ShortClosed (base 1) ArrayOrder := by
  rw [FiniteHeight.Tower.Syntax.first_eq]
  exact A.shortClosed

namespace Split

variable (l : 2 ≤ m) (B : Arithmetic (base 0) (base 1)) (X : Cells 2 P) (U : Stems m 2 P)
    {G : Arithmetic (base 1) (base 2)} {W : Cells m P}

abbrev Order (l : 2 ≤ m) (B : Arithmetic (base 0) (base 1)) (X : Cells 2 P) (U : Stems m 2 P) :=
  PickOrder.withExtra (base 1) (Preselection.prior B (lowerName X) (FiniteHeight.Index m))
    U (selection (Nat.le_of_succ_le l) B (Descent.trees B X m)) ArrayOrder

def prior : Projection (Order l B X U) P := PickOrder.prior
def before : Projection (Order l B X U) (Descent.Order l B X U) := PickOrder.drop
def table : Cells 1 (Order l B X U) := pullCells (before l B X U) (Descent.table l B X U)
def current : Stems m 1 (Order l B X U) := pullTrees (before l B X U) (Descent.current l B X U)

theorem bound (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (high : 2 ^ base m = base (m+1))
    (z : Layer W G X U) : #(Order l B X U) ≤ base (m+1) := by
  have e : Order l B X U ≃o Descent.Order l B X U × ArrayOrder := PickOrder.interchange
  exact (mk_congr e.toEquiv).le.trans (Iteration.ListName.prod (inf _)
    (Descent.size l B X U high z.size G)
      ((array_size ch).trans (mono (show 2 ≤ m+1 by omega))))

theorem build (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (high : 2 ^ base m = base (m+1))
    (z : Layer W G X U) :
    Layer (pullCells (prior l B X U) W) B (table l B X U) (current l B X U) ∧
    (prior l B X U).QuotientCC (base 2) := by
  let I := FiniteHeight.Index m
  let d := lowerName X
  let σ := Projection.left (Descent.First B X m) ArrayOrder
  let τ := compose σ (Preselection.prior B d I)
  let π := prior l B X U
  let δ := before l B X U
  let Y := table l B X U
  let V := current l B X U
  let a := Nat.le_of_succ_le l
  let C := selection a B (Descent.trees B X m)
  obtain ⟨r⟩ := split_rule_first (Descent.First B X m) (Addresses × Mu) ch
  let T := (Preselection.traces B d I).compose r B.high.unct.le τ (fun _ => rfl)
  have cc : π.QuotientCC (base 2) := PickOrder.quotient z.current z.closed T
  have up := z.tower.lift π z.factor.points G.high z.closed cc le_rfl
  obtain ⟨_,cl,_,t⟩ := Descent.steps l B X U z.current z.closed
  have over : δ.ClosedOver (base 1) := PickOrder.drop_closed array_closed
  have closed := over.closed cl
  have trees : TreesAt B V := t.lift_closed cl over
  have dec : Table.Decodes Y (lowerName (pullCells π X)) := by
    have g := (Descent.written l B X U).lift δ
    rw [lower_lift]
    simp only [lower_lift] at g
    exact g
  have eq : selection a B V = fun j => pull (PickOrder.previous
      (θ := base 1) (π := τ) (Z := U) (C := fun j => pull σ (C j))) (pull σ (C j)) := by
    unfold V current Descent.current
    rw [selection_lift,selection_lift]
    rfl
  have sides (j) : pathValue (relation G (pullTrees π U j)) = selection a B V j := by
    rw [eq]
    exact PickOrder.exact z.current z.closed T _ j
  have spare (j) (p : Order l B X U) (n : (selection a B V j)ᶜ.atCond p) :
      StemCC (pullTrees π U j) p := by
    rw [eq] at n
    apply PickOrder.unused z.current z.closed T
    exact fun r l h => n _ (p.move_le r l) h
  have f := z.factor.descend π a z.closed cc closed
  exact ⟨⟨a,bound l B X U ch high z,closed,f,trees,.next l up trees.displayed dec sides,
    fun _ => ⟨G,_,_,up,dec,fun j => ⟨sides j,spare j⟩⟩⟩,cc⟩

end Split

end Continuum.Preparation
end
