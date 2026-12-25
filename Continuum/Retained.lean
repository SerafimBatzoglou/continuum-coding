module

public import Continuum.RowPreservation

/-! # Keeping the older table readings and branch decisions

An inventory contains no evidence of a branch, a chain condition or a
table reading. The assertions about it are interpreted separately at
the forcing order and at the two-element algebra.
-/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set LevelTree FiniteHeight
open FiniteHeight.Tower (Tab Row choices regular)
open FiniteHeight.Tower.Eval

variable {P : Type} [Preorder P] {m i : ℕ}

def Reading (P : Type) [Preorder P] (W : Tab i) (a : Table.Address (base i)) (b : Bool) :=
  ∀ p : P, (hit (checkTab W) a b).atCond p

theorem Reading.keep (pos : 1 ≤ i) {W : Tab i} {a b} (h : W.Read a b) :
    Reading P W a b := by
  cases i with
  | zero => omega
  | succ k =>
    obtain ⟨C,hC,d⟩ := (Table.read_fixed (regular k) W a b (Table.enumeration a)).mp h
    intro p q _
    exact ⟨q,le_rfl,_,StationaryName.ground hC q,fun _ _ j hj => d j hj⟩

theorem Reading.read (pos : 1 ≤ i) {W : Tab i} {a b} (h : Reading Unit W a b) :
    W.Read a b := by
  cases i with
  | zero => omega
  | succ k => exact (Truth.hit_check W a b).mp (h ())

structure Inventory (m i : ℕ) where
  le : i ≤ m
  tab : ∀ j, i ≤ j → j ≤ m → Tab j
  trees : ∀ j, i ≤ j → j ≤ m → Row m j

namespace Inventory

abbrev first (D : Inventory m i) := D.trees i le_rfl D.le
abbrev table (D : Inventory m i) := D.tab i le_rfl D.le

structure Retained (D : Inventory m i) (P : Type) [Preorder P] : Prop where
  split : ∀ j l r b, (D.trees j l r b).Splitting
  top : ∀ b k u v, Reading P (D.tab m D.le le_rfl) (Tower.predicate m (b,k,u,v))
    ((D.trees m D.le le_rfl b).bit k u v)
  step : ∀ j (l : i ≤ j) (r : j < m) u v s, Reading P (D.tab j l r.le)
    (Tower.cell j (u,v,s)) (decide (D.tab (j+1) (by omega) r u v = some s))
  pattern : ∀ j (l : i ≤ j) (r : j < m) b (p : P),
    Nonempty (BranchDecisions (D.trees (j+1) (by omega) r b) p) ↔
      b ∈ choices r.le (D.trees j l r.le)

def Retained.read {D : Inventory m i} (h : Retained D Unit) (pos : 1 ≤ i) : Segment m i where
  le := D.le
  tab := D.tab
  trees := D.trees
  split := h.split
  top b k u v := (h.top b k u v).read (pos.trans D.le)
  step j l r u v s := (h.step j l r u v s).read (pos.trans l)
  pattern j l r b := (branch_truth _).symm.trans (h.pattern j l r b ())

end Inventory

namespace Segment

def inventory (S : Segment m i) : Inventory m i := ⟨S.le,S.tab,S.trees⟩

theorem retain (S : Segment m (i+1))
    (h : ∀ j (l : i+1 ≤ j) (r : j < m) b (p : P),
      Nonempty (BranchDecisions (S.trees (j+1) (by omega) r b) p) ↔
        b ∈ choices r.le (S.trees j l r.le)) : S.inventory.Retained P :=
  ⟨S.split,fun b k u v => Reading.keep (by have := S.le; omega) (S.top b k u v),
    fun j l r u v s => Reading.keep (by omega) (S.step j l r u v s),h⟩

theorem retained (S : Segment m (i+1)) (h : Keeps m i P) :
    S.inventory.Retained P :=
  S.retain (S.above h)

theorem split_retained (S : Segment m 1) (h : 2 ≤ m) (e : S.Extra h)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (B : Set Mu) :
    S.inventory.Retained (A.SplitOrder B) :=
  S.retain (fun j l r b p => S.after_split h e ch j l r b p)

end Segment

end Continuum.Preparation
end
