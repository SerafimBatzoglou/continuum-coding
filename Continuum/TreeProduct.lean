module

public import Continuum.Nodes

/-! # Products with small supports of selected independent trees -/

@[expose] public section
namespace Continuum.LevelTree
open Set Cardinal
variable {ρ τ : Cardinal.{0}} {I J : Type}

abbrev Slice (T : I → LevelTree ρ) (u : Set I) := ∀ i : u, (T i.val).Node

def Independent (τ : Cardinal.{0}) (T : I → LevelTree ρ) : Prop :=
  ∀ u : Set I, #u < τ → ChainCondition ρ (Slice T u)

/-- Values outside the support are ignored by the preorder. -/
structure Product (τ : Cardinal.{0}) (T : I → LevelTree ρ) (B : Set I) where
  supp : Set I
  sub : supp ⊆ B
  small : #supp < τ
  val : ∀ i, (T i).Node

namespace Product

variable {T : I → LevelTree ρ} {B : Set I}

instance : Preorder (Product τ T B) where
  le p q := q.supp ⊆ p.supp ∧ ∀ i ∈ q.supp, p.val i ≤ q.val i
  le_refl _ := ⟨Subset.rfl,fun _ _ => le_rfl⟩
  le_trans _ _ _ a b :=
    ⟨b.1.trans a.1,fun i hi => (a.2 _ (b.1 hi)).trans (b.2 i hi)⟩

theorem compatible (inf : ℵ₀ ≤ τ) {p q : Product τ T B}
    (h : ∀ i ∈ p.supp ∩ q.supp, Compatible (p.val i) (q.val i)) :
    Compatible p q := by
  classical
  have ex (i : I) : ∃ x : (T i).Node,
      (i ∈ p.supp → x ≤ p.val i) ∧ (i ∈ q.supp → x ≤ q.val i) := by
    by_cases a : i ∈ p.supp
    · by_cases b : i ∈ q.supp
      · obtain ⟨x,l,r⟩ := h i ⟨a,b⟩
        exact ⟨x,fun _ => l,fun _ => r⟩
      · exact ⟨p.val i,fun _ => le_rfl,fun m => (b m).elim⟩
    · exact ⟨q.val i,fun m => (a m).elim,fun _ => le_rfl⟩
  choose f l r using ex
  have sz := (mk_union_le p.supp q.supp).trans_lt (add_lt_of_lt inf p.small q.small)
  exact ⟨⟨_,union_subset p.sub q.sub,sz,f⟩,⟨subset_union_left,l⟩,⟨subset_union_right,r⟩⟩

theorem dense (inf : ℵ₀ ≤ τ) (p : Product τ T B) {i : I} (hi : i ∈ B)
    (norm : (T i).Normal) (a : Index ρ) :
    ∃ q ≤ p, i ∈ q.supp ∧ a ≤ (q.val i).height := by
  classical
  obtain ⟨x,l,b⟩ := norm.dense (p.val i) a
  have sz : #({i} ∪ p.supp : Set I) < τ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt inf
      (by rw [mk_singleton]; exact one_lt_aleph0.trans_le inf) p.small)
  let q : Product τ T B := ⟨_,union_subset (singleton_subset_iff.mpr hi) p.sub,sz,
    Function.update p.val i x⟩
  refine ⟨q,⟨subset_union_right,?_⟩,Or.inl rfl,?_⟩
  · intro j _
    by_cases e : j = i
    · subst j
      simpa [q] using l
    · simp [q,e]
  · simpa [q] using b

def Meets (p : J → Product τ T B) : Prop :=
  ∀ i ∈ B, ∀ a, ∃ j, i ∈ (p j).supp ∧ a ≤ ((p j).val i).height

theorem branch (p : J → Product τ T B) (dir : Directed (· ≥ ·) p)
    (meets : Meets p) (i : I) (hi : i ∈ B) : (T i).HasBranch := by
  let S := {x : (T i).Node | ∃ j, i ∈ (p j).supp ∧ (p j).val i = x}
  apply branch_of_cofinal S
  · rintro _ ⟨j,hj,rfl⟩ _ ⟨k,hk,rfl⟩
    obtain ⟨m,a,b⟩ := dir j k
    exact ⟨(p m).val i,a.2 i hj,b.2 i hk⟩
  · intro a
    obtain ⟨j,hj,le⟩ := meets i hi a
    exact ⟨_,⟨j,hj,rfl⟩,le⟩

/-- A single root calculation handles both the selected product and
its product with a small family of unused trees. -/
theorem product_cc (reg : τ.IsRegular) (few : Delta.FewRoots τ I)
    (eq : Order.succ τ = ρ) (indep : Independent τ T)
    {u : Set I} (small : #u < τ) (away : Disjoint u B) :
    ChainCondition ρ (Product τ T B × Slice T u) := by
  classical
  intro f
  let p := fun i => (f i).1
  let q := fun i => (f i).2
  have big : τ < #(Index ρ) := by
    rw [show #(Index ρ) = ρ from mk_ord_toType _,← eq]
    exact Order.lt_succ _
  obtain ⟨r,t,sys,ht⟩ := Delta.large_system reg few (fun i => (p i).supp)
    big (fun i => (p i).small)
  have hr : #r < τ := by
    obtain ⟨i⟩ := mk_ne_zero_iff.mp ((aleph0_pos.trans_le reg.aleph0_le).trans ht).ne'
    exact (mk_le_mk_of_subset (sys.1 _ i.property)).trans_lt (p i.val).small
  have sub : #(r ∪ u : Set I) < τ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt reg.aleph0_le hr small)
  let g : t → Slice T (r ∪ u) := fun i x =>
    if h : x.val ∈ u then q i.val ⟨x.val,h⟩ else (p i.val).val x.val
  obtain ⟨i,j,ne,z,a,b⟩ := (indep _ sub).many g (eq.ge.trans (Order.succ_le_iff.mpr ht))
  have diff : i.val ≠ j.val := fun e => ne (Subtype.ext e)
  have left : Compatible (p i.val) (p j.val) := by
    apply compatible reg.aleph0_le
    intro k hk
    have kr := sys.2 _ i.property _ j.property diff hk
    have ku : k ∉ u := fun h => disjoint_left.mp away h ((p i.val).sub hk.1)
    let x : ↥(r ∪ u) := ⟨k,Or.inl kr⟩
    exact ⟨z x,by simpa [g,x,ku] using a x,by simpa [g,x,ku] using b x⟩
  let w : Slice T u := fun k => z ⟨k.val,Or.inr k.property⟩
  have lr : w ≤ q i.val := by
    intro k
    simpa [w,g,k.property] using a ⟨k.val,Or.inr k.property⟩
  have rr : w ≤ q j.val := by
    intro k
    simpa [w,g,k.property] using b ⟨k.val,Or.inr k.property⟩
  obtain ⟨v,l,r'⟩ := left
  exact ⟨i.val,j.val,diff,(v,w),⟨l,lr⟩,⟨r',rr⟩⟩

theorem cc (reg : τ.IsRegular) (few : Delta.FewRoots τ I)
    (eq : Order.succ τ = ρ) (indep : Independent τ T) :
    ChainCondition ρ (Product τ T B) := by
  intro p
  have size : #(∅ : Set I) < τ := by
    rw [mk_eq_zero _]
    exact aleph0_pos.trans_le reg.aleph0_le
  let e : Slice T ∅ := fun i => (notMem_empty i.val i.property).elim
  obtain ⟨i,j,ne,z,l,r⟩ := product_cc reg few eq indep size (B := B) (by simp)
    (fun k => (p k,e))
  exact ⟨i,j,ne,z.1,l.1,r.1⟩

/-- In particular no dense decision system for a large antichain of an
unused small slice can be supported by this product. -/
theorem preserves (reg : τ.IsRegular) (few : Delta.FewRoots τ I)
    (eq : Order.succ τ = ρ) (indep : Independent τ T)
    {u : Set I} (small : #u < τ) (away : Disjoint u B)
    {p : Product τ T B} (D : AntichainDecisions ρ p (Slice T u)) : False :=
  D.product (product_cc reg few eq indep small away)

def single {i : I} (x : (T i).Node) : Slice T {i} := by
  rintro ⟨j,hj⟩
  have e : j = i := hj
  subst j
  exact x

theorem single_cc (reg : τ.IsRegular) (few : Delta.FewRoots τ I)
    (eq : Order.succ τ = ρ) (indep : Independent τ T)
    {i : I} (away : i ∉ B) :
    ChainCondition ρ (Product τ T B × (T i).Node) := by
  have small : #({i} : Set I) < τ := by
    rw [mk_singleton]
    exact one_lt_aleph0.trans_le reg.aleph0_le
  intro f
  obtain ⟨a,b,ne,z,l,r⟩ := product_cc reg few eq indep small
    (B := B) (by simpa using away) (fun j => ((f j).1,single (f j).2))
  let k : ↥({i} : Set I) := ⟨i,rfl⟩
  exact ⟨a,b,ne,(z.1,z.2 k),⟨l.1,l.2 k⟩,⟨r.1,r.2 k⟩⟩

/-- Conditional branch pattern in the final universe. -/
theorem pattern (p : J → Product τ T B) (dir : Directed (· ≥ ·) p) (meets : Meets p)
    (split : ∀ i, (T i).Splitting)
    (unused : ∀ i, i ∉ B → ChainCondition ρ (T i).Node) (i : I) :
    (T i).HasBranch ↔ i ∈ B := by
  constructor
  · intro h
    by_contra no
    exact (split i).no_branch (unused i no) h
  · exact branch p dir meets i

end Product

/-- The closure property for directed families of nodes is a chain
property since any two compatible nodes are comparable. -/
def NodeClosed (τ : Cardinal.{0}) (T : LevelTree ρ) : Prop :=
  ∀ {J : Type} (f : J → T.Node), #J < τ → Directed (· ≥ ·) f → ∃ x, ∀ j, x ≤ f j

namespace Product
variable {T : I → LevelTree ρ} {B : Set I}

theorem lower (reg : τ.IsRegular) (cl : ∀ i ∈ B, NodeClosed τ (T i))
    (p : J → Product τ T B) (small : #J < τ) (dir : Directed (· ≥ ·) p)
    (inf : ℵ₀ ≤ ρ) :
    ∃ q, ∀ j, q ≤ p j := by
  classical
  let s := ⋃ j, (p j).supp
  have sub : s ⊆ B := iUnion_subset fun j => (p j).sub
  have sz : #s < τ :=
    (card_iUnion_lt_iff_forall_of_isRegular reg small).mpr (fun j => (p j).small)
  have ex (i : I) : ∃ x : (T i).Node, ∀ j, i ∈ (p j).supp → x ≤ (p j).val i := by
    by_cases h : i ∈ s
    · let f := fun j : {j // i ∈ (p j).supp} => (p j.val).val i
      have directed : Directed (· ≥ ·) f := by
        intro a b
        obtain ⟨c,l,r⟩ := dir a.val b.val
        exact ⟨⟨c,l.1 a.property⟩,l.2 _ a.property,r.2 _ b.property⟩
      obtain ⟨x,hx⟩ := cl i (sub h) f
        ((mk_le_of_injective Subtype.val_injective).trans_lt small) directed
      exact ⟨x,fun j hj => hx ⟨j,hj⟩⟩
    · obtain ⟨k⟩ := Index.nonempty inf
      obtain ⟨x,hx⟩ := (T i).onto k
      exact ⟨⟨x,k,hx⟩,fun j hj => (h (mem_iUnion.mpr ⟨j,hj⟩)).elim⟩
  choose x hx using ex
  exact ⟨⟨s,sub,sz,x⟩,fun j => ⟨subset_iUnion (fun k => (p k).supp) j,fun i hi => hx i j hi⟩⟩

theorem shortClosed (reg : τ.IsRegular) (cl : ∀ i ∈ B, NodeClosed τ (T i))
    (inf : ℵ₀ ≤ ρ) : ShortClosed τ (Product τ T B) :=
  fun i p dec => lower reg cl p (Index.small i) dec.directed_ge inf

end Product
end Continuum.LevelTree
