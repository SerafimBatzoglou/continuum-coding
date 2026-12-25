module

public import Continuum.PreparationArithmetic

/-! # Checking the preservation hypotheses in each row of the descent -/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set FiniteHeight LevelTree
open FiniteHeight.Tower (inf regular Row choices)

variable {P : Type} [Preorder P] {m i : ℕ}

/-- At every subsequent stage only branchlessness matters for trees
strictly above the selection height. -/
theorem Keeps.older (h : Keeps m i P) {j} (lt : i+1 < j) {T : LevelTree (base j)}
    {p : P} (D : BranchDecisions T p) : T.HasBranch := by
  cases j with
  | zero => omega
  | succ k => exact D.ground_of_cc h.cc (inf _) (regular k) (strict lt)

/-- Any short list of elements of a ground set is decided on a cone.
This applies to index sets, tuples of nodes and chains in a node order. -/
theorem Keeps.decide_dep (h : Keeps m (i+1) P) {K : Type} {V : K → Type} (small : #K < base (i+1))
    (X : (k : K) → V k → Value P) {p : P} (total : ∀ k, (⨆ v, X k v).atCond p) :
    ∃ q ≤ p, ∃ x : (k : K) → V k, ∀ k, (X k (x k)).atCond q := by
  let ρ := base (i+1)
  obtain ⟨e⟩ := (le_def _ _).mp (small.le.trans_eq (mk_ord_toType _).symm)
  let D (a : Index ρ) (q : P) := ∀ k, e k = a → ∃ v, (X k v).atCond q
  have dense (a q) (l : q ≤ p) : ∃ r ≤ q, D a r := by
    by_cases hit : ∃ k, e k = a
    · obtain ⟨k,rfl⟩ := hit
      obtain ⟨r,d,v,w⟩ := (Value.some_at ..).mp (total k) q l
      exact ⟨r,d,fun j eq => by obtain rfl := e.injective eq; exact ⟨v,w⟩⟩
    · exact ⟨q,le_rfl,fun k eq => (hit ⟨k,eq⟩).elim⟩
  obtain ⟨f,anti,ok⟩ := h.closed.sequence p D dense
  obtain ⟨a,ha⟩ := (regular i).strict_bound small e
  choose x m using fun k => (ok (e k)).2 k rfl
  exact ⟨f a,(ok a).1,x,fun k => (X _ _).down (anti (ha k).le) (m k)⟩

theorem Keeps.decide (h : Keeps m (i+1) P) {K V : Type} (small : #K < base (i+1))
    (X : K → V → Value P) {p : P} (total : ∀ k, (⨆ v, X k v).atCond p) :
    ∃ q ≤ p, ∃ x : K → V, ∀ k, (X k (x k)).atCond q :=
  h.decide_dep (V := fun _ => V) small X total

theorem Keeps.same (h : Keeps m (i+1) P) {I : Type} {T : I → LevelTree (base (i+1))}
    (F : FamilyAt (base i) T) {u : Set I} (size : #u < base i) :
    PreservesCC (base (i+1)) P (Slice T u) :=
  PreservesCC.closed (regular i) h.closed (F.independent u size)

structure BeforeSelection (m i : ℕ) (P : Type) [Preorder P] : Prop extends Keeps m i P where
  knaster : PairKnaster (base (i+1)) P

theorem BeforeSelection.next (h : BeforeSelection m i P) {I : Type}
    {T : I → LevelTree (base (i+1))} (F : FamilyAt (base i) T)
    {u : Set I} (size : #u < base i) : PreservesCC (base (i+1)) P (Slice T u) :=
  PreservesCC.knaster (regular i) h.knaster (F.independent u size)

variable (le : i+1 ≤ m) (arith : Lower (i+1)) (top : 2 ^ base m = base (m+1))

include le arith top

theorem make_table (d : Table.Address (base (i+1)) → Bool) :
    BeforeSelection m (i+1) (Table.Cond d) := by
  have kn : PairKnaster (base (i+1+1)) (Table.Cond d) := by
    rw [← succ (i+1)]
    exact Table.Cond.pairKnaster (inf i)
      ((arith _ (Nat.lt_succ_self i)).trans (succ i).symm) (succ i)
  have sz := table (regular i) (mono le) (succ m) (large_power top) d
  exact ⟨keeps le (regular i) arith top (Table.Cond.shortClosed (regular i))
    (cc_of_knaster (inf _) kn) (DenseSize.of_size sz),kn⟩

theorem make_trees (A : Sealing.Arithmetic (base i) (base (i+1))) :
    BeforeSelection m (i+1) (Sealing.J A (Index (base (m+1)))) := by
  have kn : PairKnaster (base (i+1+1)) (Sealing.J A (Index (base (m+1)))) := by
    rw [← succ (i+1)]
    exact Sealing.J.knaster
  have sz := trees A (mono le) (succ m) (large_power top) (I := Index (base (m+1)))
    (mk_ord_toType _).le
  exact ⟨keeps le (regular i) arith top Sealing.J.closed
    (cc_of_knaster (inf _) kn) (DenseSize.of_size sz),kn⟩

/-- The arithmetic here does not include the power set at i+1.
The new lower family has already been constructed. -/
theorem select (higher : i+1 < m) (U : Row m (i+1+1)) (T : Row m (i+1))
    (F : FamilyAt (base (i+1)) U) :
    Keeps m (i+1) (Product (base (i+1)) U (choices le T)) := by
  obtain ⟨cl,cc,_⟩ := Product.selection (base_regular _) (power _ arith) (succ _) F (choices le T)
  have size := branches (inf _) (strict (Nat.lt_succ_self (i+1))) (mono higher)
    (succ m) (large_power top) (mk_ord_toType _).le U (choices le T)
  exact keeps le (regular i) arith top cl cc size

end Continuum.Preparation
end
