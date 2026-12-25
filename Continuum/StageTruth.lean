module

public import Continuum.CardinalSteps

/-! # Reading intermediate data in the Boolean and two-valued interpretations

The same tree predicate uses named antichains before interpretation
and ordinary antichains after interpretation. This also identifies
the meanings of the enumeration, table and preservation assertions.
-/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Set Cardinal Value LevelTree Sealing
open FiniteHeight (base)
open FiniteHeight.Tower (regular Tab)
open FiniteHeight.Tower.Eval
open BooleanTest.Truth (join)

variable {P R : Type} [Preorder P] [Preorder R] {κ μ θ ρ : Cardinal.{0}}
    {i m : ℕ} {I : Type}

theorem enum_truth : Enumerates Unit κ μ ↔ 2 ^ κ ≤ μ := by
  rw [← show #(Index κ) = κ from mk_ord_toType _,← mk_set]
  simp only [mk_ord_toType]
  constructor
  · rintro ⟨F,hit⟩
    have onto : Function.Surjective (fun j => Truth.points (F j)) := by
      intro X
      obtain ⟨_,_,j,g⟩ := hit (Truth.name X) ()
      exact ⟨j,Set.ext fun k => g k () le_rfl⟩
    exact (mk_le_of_surjective onto).trans_eq (mk_ord_toType _)
  · intro size
    exact Enumerates.of_small size Truth.name
      (fun X p => ⟨p,le_rfl,Truth.points X,fun _ _ _ => Iff.rfl⟩)

theorem successor_truth (i : ℕ) :
    Enumerates Unit (base i) (base (i+1)) ↔ 2 ^ base i = base (i+1) := by
  rw [enum_truth,← FiniteHeight.succ]
  exact ⟨fun h => le_antisymm h (Order.succ_le_iff.mpr (Cardinal.cantor _)),Eq.le⟩

theorem preserved_truth (reg : RegularHeight ρ) :
    PreservesCC ρ Unit R ↔ ChainCondition ρ R := by
  have cc : ChainCondition ρ Unit := by
    let _ := reg.no_max
    obtain ⟨i⟩ := Index.nonempty reg.unct.le
    obtain ⟨j,l⟩ := exists_gt i
    exact fun _ => ⟨i,j,l.ne,(),le_rfl,le_rfl⟩
  rw [PreservesCC.iff_product reg cc]
  constructor
  · intro h f
    obtain ⟨i,j,n,a,l,r⟩ := h (fun i => ((),f i))
    exact ⟨i,j,n,a.2,l.2,r.2⟩
  · intro h f
    obtain ⟨i,j,n,a,l,r⟩ := h (fun i => (f i).2)
    exact ⟨i,j,n,((),a),⟨le_rfl,l⟩,⟨le_rfl,r⟩⟩

theorem branch_truth (T : LevelTree ρ) : Nonempty (BranchDecisions T ()) ↔ T.HasBranch := by
  constructor
  · rintro ⟨b⟩
    choose f hf using fun j => (b.dense j () le_rfl).choose_spec.2
    exact ⟨f,fun j => b.level (hf j),fun _ _ l => b.coherent l (hf _) (hf _) ⟨(),le_rfl,le_rfl⟩⟩
  · exact fun h => ⟨BranchDecisions.of_ground () h⟩

structure TableAt (d : Table.Address (base (i+1)) → Bool) (Z : Cells (i+1) P) : Prop where
  functional : ∀ p, Functional Z p
  readings : ∀ b, hit Z b (d b) = ⊤

theorem table_forced (d : Table.Address (base (i+1)) → Bool) :
    TableAt d (Table.Cond.written d) := by
  refine ⟨fun _ _ _ _ _ _ _ => Table.Cond.unique_value d,fun b => top_unique ?_⟩
  intro p _ q _
  exact ⟨q,le_rfl,_,Table.Cond.visit_club d (regular i) b q,
    fun r _ j => Table.Cond.visit_bit d b j r⟩

theorem TableAt.read {d : Table.Address (base (i+1)) → Bool} {Z : Cells (i+1) Unit}
    (t : TableAt d Z) (b) : (Truth.tab Z).Read b (d b) := by
  rw [← Truth.hit_check,Truth.tab_eq (t.functional ()),t.readings]
  trivial

variable {A : Arithmetic θ ρ}

structure TreesAt (A : Arithmetic θ ρ) (Z : I → Stem ρ → Value P) : Prop where
  initial : ∀ p i h, ∃ q ≤ p, ∃ a : Approx θ ρ, h ≤ a.height ∧
    ∀ r ≤ q, ∀ s : Stem ρ, s.ht ≤ h → ((Z i s).atCond r ↔ s ∈ a.body)
  product : ∀ p (u : Set I), #u < θ → ∀ X : Index ρ → u → Stem ρ → Value P,
    (∀ j i, (⨆ s, X j i s).atCond p) →
    (∀ j i s q, q ≤ p → (X j i s).atCond q → (Z i.val s).atCond q) →
    ∃ q ≤ p, ∃ j k, j ≠ k ∧ ∃ x y z : u → Stem ρ, z ≤ x ∧ z ≤ y ∧
      ∀ i, (X j i (x i)).atCond q ∧ (X k i (y i)).atCond q ∧ (Z i.val (z i)).atCond q

theorem trees_forced (A : Arithmetic θ ρ) (I : Type) : TreesAt A (J.tree (I := I) A) :=
  ⟨J.initial,fun _ _ size => J.full_cc size⟩

namespace TreesAt
variable {Z : I → Stem ρ → Value Unit} (h : TreesAt A Z)

def realization (i : I) : Realization A where
  nodes := Truth.points (Z i)
  initial b := by
    obtain ⟨_,_,a,l,g⟩ := h.initial () i b
    exact ⟨a,l,g () le_rfl⟩

theorem family : FamilyAt θ (fun i => (h.realization i).tree) := by
  apply realized
  intro u small f
  let X (j : Index ρ) (i : u) (s : Stem ρ) := Value.const Unit (s = (f j i).val)
  obtain ⟨_,_,j,k,n,x,y,z,l,r,a⟩ := h.product () u small X
    (fun j i => (join _).mpr ⟨_,rfl⟩) (fun b i s q _ eq =>
      (show s = (f b i).val from eq).symm ▸ (f b i).property)
  refine ⟨j,k,n,fun i => ⟨z i,(a i).2.2⟩,fun i => ?_,fun i => ?_⟩
  · exact (l i).trans_eq (a i).1
  · exact (r i).trans_eq (a i).2.1

end TreesAt
end Continuum.Preparation
end
