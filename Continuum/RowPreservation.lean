module

public import Continuum.StageTruth

/-! # The two family preservation arguments in the finite descent -/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value LevelTree
open FiniteHeight (base)
open FiniteHeight.Tower (regular)
open BooleanTest.Truth (join)

variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {m i : ℕ}
  {I : Type} {T : I → LevelTree ρ}

/-- Names of a short dependent tuple are locally represented by a single tuple.
Use constant fibers for index lists and node chains, and node fibers for a
full product after deciding its indices. -/
def ListsAt (θ : Cardinal.{0}) (P : Type) [Preorder P] :=
  ∀ {K : Type} {V : K → Type}, #K < θ → ∀ (X : ∀ k, V k → Value P) (p : P),
    (∀ k, (⨆ v, X k v).atCond p) →
    ∃ q ≤ p, ∃ x : ∀ k, V k, ∀ k, (X k (x k)).atCond q

def ClosedAt (θ : Cardinal.{0}) (P : Type) [Preorder P] (R : Type) [Preorder R] :=
  ∀ {K : Type}, #K < θ → ∀ (X : K → R → Value P) (p : P),
    (∀ k, (⨆ v, X k v).atCond p) →
    (∀ q ≤ p, ∀ x : K → R, (∀ k, (X k (x k)).atCond q) → Directed (· ≥ ·) x) →
    ∃ q ≤ p, ∃ x : K → R, (∀ k, (X k (x k)).atCond q) ∧ ∃ y, ∀ k, y ≤ x k

structure FamilyLaw (θ : Cardinal.{0}) (P : Type) [Preorder P] (T : I → LevelTree ρ) : Prop where
  normal : ∀ i, (T i).Normal
  split : ∀ i, (T i).Splitting
  width : ∀ i h, #((T i).level h) ≤ θ
  lists : ListsAt θ P
  nodes : ∀ i, ClosedAt θ P (T i).Node
  slices : ∀ u : Set I, #u < θ → PreservesCC ρ P (Slice T u)

theorem FamilyLaw.of_slices (F : FamilyAt θ T) (short : ListsAt θ P)
    (cc : ∀ u : Set I, #u < θ → PreservesCC ρ P (Slice T u)) : FamilyLaw θ P T := by
  refine ⟨F.normal,F.split,F.width,short,?_,cc⟩
  intro i K small X p total dir
  obtain ⟨q,l,x,h⟩ := short (V := fun _ => (T i).Node) small X p total
  exact ⟨q,l,x,h,F.closed i x small (dir q l x h)⟩

theorem FamilyLaw.read (reg : RegularHeight ρ) (h : FamilyLaw θ Unit T) : FamilyAt θ T := by
  refine ⟨h.normal,h.split,h.width,?_,fun u s => (preserved_truth reg).mp (h.slices u s)⟩
  intro i K f small dir
  let X (k : K) (v : (T i).Node) := Value.const Unit (v = f k)
  have eq (x : K → (T i).Node) (hx : ∀ k, (X k (x k)).atCond ()) : x = f := funext hx
  obtain ⟨_,_,x,hx,y,hy⟩ := h.nodes i small X () (fun k => (join _).mpr ⟨_,rfl⟩)
    (fun _ _ x hx => (eq x hx).symm ▸ dir)
  exact ⟨y,eq x hx ▸ hy⟩

theorem Keeps.lists (h : Keeps m (i+1) P) (l : θ ≤ base (i+1)) : ListsAt θ P :=
  fun {_ _} s X _ a => h.decide_dep (s.trans_le l) X a

theorem Keeps.current (h : Keeps m (i+1) P) {U : I → LevelTree (base (i+1))}
    (F : FamilyAt (base i) U) : FamilyLaw (base i) P U :=
  .of_slices F (h.lists (FiniteHeight.mono (Nat.le_succ i))) (fun _ => h.same F)

theorem BeforeSelection.higher (h : BeforeSelection m (i+1) P)
    {U : I → LevelTree (base (i+1+1))} (F : FamilyAt (base (i+1)) U) :
    FamilyLaw (base (i+1)) P U :=
  .of_slices F (h.toKeeps.lists le_rfl) (fun _ => h.next F)

structure Powers (m i : ℕ) (P : Type) [Preorder P] : Prop where
  low : ∀ j < i, Enumerates P (base j) (base (j+1))
  high : Enumerates P (base m) (base (m+1))

structure ArithmeticAt (m i : ℕ) : Prop where
  low : Lower i
  high : 2 ^ base m = base (m+1)

theorem Powers.read (h : Powers m i Unit) : ArithmeticAt m i :=
  ⟨fun j l => (successor_truth j).mp (h.low j l),(successor_truth m).mp h.high⟩

theorem ArithmeticAt.restrict (h : ArithmeticAt m (i+1)) : ArithmeticAt m i :=
  ⟨fun j l => h.low j (Nat.lt_succ_of_lt l),h.high⟩

structure Safe (m i : ℕ) (P : Type) [Preorder P] : Prop extends Powers m i P where
  nonempty : Nonempty P
  cards : Uncollapsed P
  large : Large.Inamdar23 → Large.Inamdar29 → ∀ δ, Large.Supercompact δ → Large.Survives δ P

theorem Keeps.safe (h : Keeps m (i+1) P) (rules : Fact3) : Safe m (i+1) P :=
  ⟨⟨h.low,h.high⟩,nonempty_of_closed (FiniteHeight.Tower.inf _) h.closed,
   h.all_cardinals rules,fun a b _ d => Large.preparation a b d h⟩

end Continuum.Preparation
end
