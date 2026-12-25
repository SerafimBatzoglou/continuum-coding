module

public import Continuum.Retained

/-! # The two top forcings and their output -/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set LevelTree FiniteHeight
open FiniteHeight.Tower (Tab Row choices topBits lowerBits regular)
open FiniteHeight.Tower.Eval (Cells Truth.tab)

variable {P : Type} [Preorder P] {m i : ℕ}

/-- The extra chain condition comes only from the most recent product.
It is vacuous at the top. -/
def Unused (S : Segment m i) :=
  ∀ h : i < m, ∀ b ∉ choices S.le (S.trees i le_rfl S.le),
    ChainCondition (base (i+1)) (S.trees (i+1) (Nat.le_succ i) h b).Node

/-- The induction assertion after forcing at height ℵ_(i+1). -/
structure Prepared (m i : ℕ) where
  arith : ArithmeticAt m (i+1)
  data : Segment m (i+1)
  current : FamilyAt (base i) data.inventory.first
  unused : Unused data

/-- Keep the decision of all short lists with the tree family. In particular
no new small set of indices or tuple of nodes is omitted by the product test. -/
def NewTrees (m i : ℕ) (P : Type) [Preorder P] :=
  ListsAt (base (i+1)) P ∧ ∃ A : Sealing.Arithmetic (base i) (base (i+1)),
    ∃ Z : FiniteHeight.Index m → Sealing.Stem (base (i+1)) → Value P, TreesAt A Z

theorem plant (le : i+1 ≤ m) (a : ArithmeticAt m (i+1)) :
    ∃ (P : Type) (_ : Preorder P), BeforeSelection m (i+1) P ∧ NewTrees m i P := by
  let A := arithmetic i a.low
  have k := make_trees le a.low a.high A
  exact ⟨_,_,k,k.toKeeps.lists le_rfl,A,_,trees_forced A _⟩

theorem NewTrees.read (h : NewTrees m i Unit) :
    ∃ T : Row m (i+1), FamilyAt (base i) T := by
  obtain ⟨_,_,_,t⟩ := h
  exact ⟨_,t.family⟩

def TopTrees (m : ℕ) (P : Type) [Preorder P] :=
  Powers (m+1) (m+1) P ∧ NewTrees (m+1) m P

def TopTable (m : ℕ) (P : Type) [Preorder P] :=
  Powers (m+1) (m+1) P ∧ ∃ T : Row (m+1) (m+1), FamilyLaw (base m) P T ∧
    ∃ Z : Cells (m+1) P, TableAt (topBits T) Z

theorem top_trees (rules : Fact3) (h : Lower (m+1+1)) :
    ∃ (P : Type) (_ : Preorder P), Safe (m+1) (m+1) P ∧ TopTrees m P := by
  obtain ⟨P,r,k,t⟩ := plant (le_refl (m+1))
    ⟨fun j l => h j (Nat.lt_succ_of_lt l),h _ (Nat.lt_succ_self _)⟩
  have s := k.toKeeps.safe rules
  exact ⟨P,r,s,s.toPowers,t⟩

theorem top_table (rules : Fact3) (h : TopTrees m Unit) :
    ∃ (P : Type) (_ : Preorder P), Safe (m+1) (m+1) P ∧ TopTable m P := by
  obtain ⟨T,F⟩ := h.2.read
  have a := h.1.read
  have k := (make_table le_rfl a.low a.high (topBits T)).toKeeps
  have s := k.safe rules
  exact ⟨_,_,s,s.toPowers,T,k.current F,_,table_forced _⟩

theorem TopTable.read (h : TopTable m Unit) : Nonempty (Prepared (m+1) m) := by
  obtain ⟨a,T,F,Z,t⟩ := h
  have f := F.read (regular m)
  refine ⟨⟨a.read,Segment.fromTop T f.split _ t.read,?_,?_⟩⟩
  · simpa [Inventory.first,Segment.inventory,Segment.fromTop] using f
  · exact fun h => (lt_irrefl _ h).elim

end Continuum.Preparation
end
