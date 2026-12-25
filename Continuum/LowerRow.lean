module

public import Continuum.TopRow

/-! # The table, new family and branch product of a single descent

The upper row is tested for independence only through the first two
forcings. The product needs powers strictly below the selection height.
-/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set LevelTree FiniteHeight
open FiniteHeight.Tower (Tab Row choices lowerBits regular)
open FiniteHeight.Tower.Eval (Cells Truth.tab)

variable {P : Type} [Preorder P] {m i : ℕ}

def LowerTable (m i : ℕ) (P : Type) [Preorder P] :=
  Powers m (i+1) P ∧ ∃ D : Inventory m (i+1+1), D.Retained P ∧
    FamilyLaw (base (i+1)) P D.first ∧
    ∃ Z : Cells (i+1) P, TableAt (lowerBits D.table) Z

def LowerTrees (m i : ℕ) (P : Type) [Preorder P] :=
  Powers m (i+1) P ∧ ∃ D : Inventory m (i+1+1), D.Retained P ∧
    FamilyLaw (base (i+1)) P D.first ∧
    (∃ W : Tab (i+1), ∀ b, Reading P W b (lowerBits D.table b)) ∧ NewTrees m i P

structure SelectionAt (D : Inventory m (i+1+1)) (T : Row m (i+1))
    (P : Type) [Preorder P] : Prop where
  pattern : ∀ (p : P) b,
    Nonempty (BranchDecisions (D.first b) p) ↔ b ∈ choices (Nat.le_of_succ_le D.le) T
  unused : ∀ b ∉ choices (Nat.le_of_succ_le D.le) T,
    PreservesCC (base (i+1+1)) P (D.first b).Node

def Selected (m i : ℕ) (P : Type) [Preorder P] :=
  Powers m (i+1) P ∧ ∃ D : Inventory m (i+1+1), D.Retained P ∧
    (∃ W : Tab (i+1), ∀ b, Reading P W b (lowerBits D.table b)) ∧
    ∃ T : Row m (i+1), FamilyLaw (base i) P T ∧ SelectionAt D T P

theorem lower_table (rules : Fact3) (h : Prepared m (i+1)) :
    ∃ (P : Type) (_ : Preorder P), Safe m (i+1) P ∧ LowerTable m i P := by
  have a := h.arith.restrict
  have k := make_table (Nat.le_of_succ_le h.data.le) a.low a.high
    (lowerBits h.data.inventory.table)
  have s := k.toKeeps.safe rules
  exact ⟨_,_,s,s.toPowers,_,h.data.retained k.toKeeps,k.higher h.current,_,table_forced _⟩

theorem lower_trees (rules : Fact3) (h : LowerTable m i Unit) :
    ∃ (P : Type) (_ : Preorder P), Safe m (i+1) P ∧ LowerTrees m i P := by
  obtain ⟨a,D,h,F,Z,t⟩ := h
  obtain ⟨P,r,k,T⟩ := plant (Nat.le_of_succ_le D.le) a.read
  have s := k.toKeeps.safe rules
  exact ⟨P,r,s,s.toPowers,D,(h.read (by omega)).retained k.toKeeps,
    k.higher (F.read (regular _)),⟨_,fun b => Reading.keep (by omega) (t.read b)⟩,T⟩

theorem branch_product (rules : Fact3) (h : LowerTrees m i Unit) :
    ∃ (P : Type) (_ : Preorder P), Safe m (i+1) P ∧ Selected m i P := by
  obtain ⟨a,D,h,F,⟨W,w⟩,t⟩ := h
  obtain ⟨T,f⟩ := t.read
  have A := a.read
  have U := F.read (regular _)
  have le := Nat.le_of_succ_le D.le
  have k := select le A.low A.high D.le D.first T U
  have s := k.safe rules
  obtain ⟨_,_,_,unused,br⟩ := Product.selection (base_regular _)
    (power _ A.low) (succ _) U (choices le T)
  exact ⟨_,_,s,s.toPowers,D,(h.read (by omega)).retained k,
    ⟨W,fun b => Reading.keep (by omega) ((w b).read (by omega))⟩,T,
    k.current f,br,unused⟩

theorem Selected.read (h : Selected m i Unit) : Nonempty (Prepared m i) := by
  obtain ⟨a,D,h,⟨W,w⟩,T,F,sel⟩ := h
  have f := F.read (regular i)
  let S := h.read (by omega)
  let V := S.prepend T f.split W (fun b => (w b).read (by omega))
    (fun b => (branch_truth _).symm.trans (sel.pattern () b))
  refine ⟨⟨a.read,V,?_,?_⟩⟩
  · simpa [Inventory.first,Segment.inventory,V,Segment.prepend] using f
  · intro r b away
    have z := (preserved_truth (regular (i+1))).mp (sel.unused b (by
      simpa [V,Segment.prepend] using away))
    have eq : V.trees (i+1+1) (Nat.le_succ _) r b = D.first b := by
      dsimp only [V,Segment.prepend]
      rw [dite_eq_left (show i+1 < i+1+1 by omega)]
      rfl
    exact (congrArg (fun U : Tower.Tree (i+1+1) =>
      ChainCondition (base (i+1+1)) U.Node) eq).mpr z

end Continuum.Preparation
end
