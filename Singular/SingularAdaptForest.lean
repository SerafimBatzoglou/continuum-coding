import SingularAdaptStep
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

abbrev Forest (J : Type) := Grove.Stage Start (height 0) (height 1) J

theorem initial : Iterated 1 Start := .succ Preparation.Batch.start .zero

theorem forestClosed : ShortClosed ℵ₁ (Forest J) := by
  have s := Grove.adjusted initial (show 0 ≤ 1 from Nat.zero_le _)
  have cl := startClosed
  rw [← Arrays.first_card] at cl ⊢
  exact (treesClosed (height_reg 0) s).closed cl

def forest (J : Type) (j : J) : Grove.Levels (Forest J) (height 0) (height 1) :=
  (Grove.Stage.display (Grove.adjusted initial (Nat.zero_le _)) (height_reg 0) j).choose

theorem displays (j : J) : Grove.Stage.Displays j (forest J j) :=
  (Grove.Stage.display (Grove.adjusted initial (Nat.zero_le _)) (height_reg 0) j).choose_spec

theorem isTree (j : J) : Grove.Tree (forest J j) :=
  (displays j).tree (Grove.adjusted initial (Nat.zero_le _))
    (Grove.Stage.adjusted_fusion initial (Nat.zero_le _))

theorem independent (J : Type) : Grove.ProductCC (forest J) :=
  Grove.Stage.full_cc (Grove.adjusted initial (Nat.zero_le _))
    (Grove.Stage.adjusted_fusion initial (Nat.zero_le _))
    isRegular_aleph0 (height_strict (Nat.lt_succ_self 0)) displays

theorem treeThin (h : height 1 ≤ τ) (pow : τ ^ ℵ₀ ≤ τ) :
    ThinDense (Grove.Stage.prior Start (height 0) (height 1) J) (Order.succ τ) := by
  have sz : #(Ix (width 0)) < height 1 := (mk_ord_toType _).trans_lt (Order.lt_succ _)
  obtain ⟨C,all⟩ := initial.data.matrices (Nat.lt_succ_self 0) sz sz
  exact Grove.Stage.thin (C := C) all (infinite 0) (height_le 0) rfl h pow

theorem treeSize (h : width 1 ≤ τ) (pow : τ ^ ℵ₀ = τ) (sm : #J ≤ τ) :
    DenseSize τ (Forest J) := by
  have sz : #(Ix (width 0)) < height 1 := (mk_ord_toType _).trans_lt (Order.lt_succ _)
  obtain ⟨C,all⟩ := initial.data.matrices (Nat.lt_succ_self 0) sz sz
  exact Grove.Stage.density (C := C) all (infinite 0) (height_le 0) rfl
    ((height_le 1).trans h) sm pow (DenseSize.of_size (initial.data.small.trans h))

end Singular.Signal.Adapt
end
