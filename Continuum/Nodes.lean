module

public import Continuum.BranchPreservation
public import Continuum.ChainPreservation

/-! # Forcing with a tree, branches from cofinal sets and antichains from splitting -/

@[expose] public section
namespace Continuum.LevelTree
open Cardinal Set
variable {ρ : Cardinal.{0}} {T : LevelTree ρ}

/-- Conditions are nodes. Extension is stronger. -/
structure Node (T : LevelTree ρ) where
  val : Index ρ
  height : Index ρ
  mem : val ∈ T.level height

namespace Node
variable {x y z : Node T}

theorem ext (h : x.val = y.val) : x = y := by
  have e := T.disjoint (h ▸ x.mem : y.val ∈ T.level x.height) y.mem
  cases x
  cases y
  congr

instance : PartialOrder (Node T) where
  le x y := x = y ∨ T.pred y.val x.val
  le_refl _ := Or.inl rfl
  le_trans x y z h k := by
    rcases h with rfl|h
    · exact k
    rcases k with rfl|k
    · exact Or.inr h
    · exact Or.inr (T.trans k h)
  le_antisymm x y h k := by
    rcases h with e|h
    · exact e
    rcases k with e|k
    · exact e.symm
    · exact (T.irrefl _ (T.trans k h)).elim

theorem height_le (h : x ≤ y) : y.height ≤ x.height := by
  rcases h with rfl|p
  · exact le_rfl
  · exact (T.increasing y.mem x.mem p).le

theorem comparable (h : Compatible x y) : x ≤ y ∨ y ≤ x := by
  obtain ⟨w,a,b⟩ := h
  rcases a with rfl|a
  · exact Or.inl b
  rcases b with rfl|b
  · exact Or.inr (Or.inr a)
  rcases T.linear a b with p|p|p
  · exact Or.inr (Or.inr p)
  · exact Or.inl (Or.inl (ext p))
  · exact Or.inl (Or.inr p)

theorem pred_of_lt (h : Compatible x y) (lt : x.height < y.height) :
    T.pred x.val y.val := by
  rcases comparable h with le|rfl|p
  · exact (lt.not_ge (height_le le)).elim
  · exact (lt_irrefl _ lt).elim
  · exact p

theorem same (h : Compatible x y) (eq : x.height = y.height) : x = y := by
  rcases comparable h with e|e
  · rcases e with e|p
    · exact e
    · exact ((T.increasing y.mem x.mem p).ne eq.symm).elim
  · rcases e with e|p
    · exact e.symm
    · exact ((T.increasing x.mem y.mem p).ne eq).elim

theorem project (x : Node T) {i : Index ρ} (h : i ≤ x.height) :
    ∃ y : Node T, y.height = i ∧ x ≤ y := by
  rcases h.eq_or_lt with rfl|lt
  · exact ⟨x,rfl,le_rfl⟩
  · obtain ⟨u,⟨hu,p⟩,_⟩ := T.previous lt x.mem
    exact ⟨⟨u,i,hu⟩,rfl,Or.inr p⟩

end Node

def Normal (T : LevelTree ρ) : Prop :=
  ∀ (x : Node T) (j), x.height < j → ∃ y : Node T, y ≤ x ∧ y.height = j

theorem Normal.dense (h : T.Normal) (x : Node T) (i : Index ρ) :
    ∃ y ≤ x, i ≤ y.height := by
  rcases le_or_gt i x.height with le|lt
  · exact ⟨x,le_rfl,le⟩
  obtain ⟨y,le,eq⟩ := h x i lt
  exact ⟨y,le,eq.ge⟩

theorem branch_of_cofinal (S : Set (Node T))
    (compat : ∀ x ∈ S, ∀ y ∈ S, Compatible x y)
    (cof : ∀ i, ∃ x ∈ S, i ≤ x.height) : T.HasBranch := by
  choose x hx above using cof
  choose y hy below using fun i => (x i).project (above i)
  refine ⟨fun i => (y i).val,fun i => by simpa only [hy i] using (y i).mem,?_⟩
  intro i j lt
  obtain ⟨w,a,b⟩ := compat _ (hx i) _ (hx j)
  exact Node.pred_of_lt (x := y i) (y := y j)
    ⟨w,a.trans (below i),b.trans (below j)⟩ (by rwa [hy,hy])

def Splitting (T : LevelTree ρ) : Prop :=
  ∀ x : Node T, ∃ y z : Node T, y ≤ x ∧ z ≤ x ∧ y ≠ z ∧
    x.height < y.height ∧ y.height = z.height ∧
    ∀ k, x.height < k → y.height ≤ k

/-- A branch leaves an incompatible extension behind at every level. -/
theorem Splitting.no_branch (h : T.Splitting) (cc : ChainCondition ρ (Node T)) :
    ¬ T.HasBranch := by
  rintro ⟨f,hf,pred⟩
  let b : Index ρ → Node T := fun i => ⟨f i,i,hf i⟩
  have chain : Antitone b := by
    intro i j le
    rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact Or.inr (pred lt)
  have alt (i : Index ρ) : ∃ x : Node T, x ≤ b i ∧ x ≠ b x.height ∧
      ∀ k, i < k → x.height ≤ k := by
    obtain ⟨y,z,u,v,ne,_,eq,nextH⟩ := h (b i)
    by_cases e : y = b y.height
    · refine ⟨z,v,?_,by rw [← eq]; exact nextH⟩
      rw [← eq]
      exact fun he => ne (e.trans he.symm)
    · exact ⟨y,u,e,nextH⟩
  choose x hx diff nextH using alt
  have bad (i j) (lt : i < j) (c : Compatible (x i) (x j)) : False := by
    obtain ⟨w,u,v⟩ := c
    exact diff i (Node.same ⟨w,u,v.trans ((hx j).trans (chain (nextH i j lt)))⟩ rfl)
  obtain ⟨i,j,ne,c⟩ := cc x
  rcases ne.lt_or_gt with lt|lt
  · exact bad i j lt c
  · obtain ⟨w,u,v⟩ := c
    exact bad j i lt ⟨w,v,u⟩

end Continuum.LevelTree
