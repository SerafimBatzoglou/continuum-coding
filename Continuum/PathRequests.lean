module

public import Continuum.BinaryTree

/-! # Continuing a short chain through a directed union of approximations -/

@[expose] public section
noncomputable section
namespace Continuum.Sealing
open Cardinal Set Stem

variable {ρ θ : Cardinal.{0}} {I : Type}

theorem chain_union {J : Type} (s : J → Set (Stem ρ)) (h : ∀ i, Chain (s i))
    (dir : Directed (· ⊆ ·) s) : Chain (⋃ i, s i) := by
  intro a ha b hb le
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := mem_iUnion.mp hb
  obtain ⟨k,l,r⟩ := dir i j
  exact h k a (l hi) b (r hj) le

structure Request (θ : Cardinal.{0}) (t : Set (Stem ρ)) where
  nodes : Set (Stem ρ)
  sub : nodes ⊆ t
  small : #nodes < θ
  chain : Chain nodes

namespace Request

variable {t : Set (Stem ρ)}

instance : Preorder (Request θ t) where
  le p q := q.nodes ⊆ p.nodes
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := k.trans h

theorem closed (reg : θ.IsRegular) : ShortClosed θ (Request θ t) := by
  intro i p h
  have dir : Directed (· ⊆ ·) (fun j => (p j).nodes) := by
    intro a b
    exact ⟨max a b,h (le_max_left _ _),h (le_max_right _ _)⟩
  exact ⟨⟨_,iUnion_subset (fun j => (p j).sub),
    (card_iUnion_lt_iff_forall_of_isRegular reg (Index.small i)).mpr (fun j => (p j).small),
    chain_union _ (fun j => (p j).chain) dir⟩,fun j => subset_iUnion (fun k => (p k).nodes) j⟩

theorem count (few : Delta.FewRoots θ (Stem ρ)) (sz : #t ≤ θ) :
    #(Request θ t) ≤ θ := by
  let f : Request θ t → Delta.Roots θ t := fun q => ⟨_,q.sub,q.small⟩
  have inj : Function.Injective f := by
    intro a b e
    have h : a.nodes = b.nodes := congrArg Subtype.val e
    cases a
    cases b
    congr
  exact (mk_le_of_injective inj).trans (few _ sz)

end Request

namespace Approx
variable (p : I → Approx θ ρ)

def pool := ⋃ i, (p i).body

theorem body_size (reg : θ.IsRegular) (eq : Order.succ θ = ρ) (a : Approx θ ρ) :
    #a.body ≤ θ := by
  let f : ↥a.top × ↥(Iic a.height) → a.body :=
    fun z => ⟨_,project z.1.property z.2.property⟩
  have onto : Function.Surjective f := by
    rintro ⟨s,l,x,hx,fit⟩
    exact ⟨(⟨x,hx⟩,⟨s.ht,l⟩),Subtype.ext fit.eq⟩
  have le : #(Iic a.height) ≤ θ := by
    rw [← Iio_union_right]
    exact (mk_union_le _ _).trans ((add_le_add
      (Order.lt_succ_iff.mp ((Index.small _).trans_eq eq.symm))
      (by rw [mk_singleton]; exact one_le_aleph0.trans reg.aleph0_le)).trans_eq
        (add_eq_self reg.aleph0_le))
  apply (mk_le_of_surjective onto).trans
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' a.size le).trans_eq (mul_eq_self reg.aleph0_le)

theorem pool_size (reg : θ.IsRegular) (eq : Order.succ θ = ρ) (sz : #I ≤ θ) :
    #(pool p) ≤ θ :=
  Delta.union_bound reg.aleph0_le sz fun _ => body_size reg eq _

variable (dir : Directed (· ≥ ·) p)
include dir

theorem mem_at {s : Stem ρ} (m : s ∈ pool p) (i : I) (l : s.ht ≤ (p i).height) :
    s ∈ (p i).body := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp m
  obtain ⟨k,a,b⟩ := dir i j
  exact (a.2 _ l).mp (keeps b hj)

theorem reach_request (reg : θ.IsRegular) (i : I) (q : Request θ (pool p)) :
    ∃ r ≤ q, ∃ s ∈ r.nodes, s.ht = (p i).height := by
  by_cases low : ∀ s ∈ q.nodes, s.ht ≤ (p i).height
  · obtain ⟨x,hx,fit⟩ := (p i).closed _ q.small q.chain
      (fun _ m => mem_at p dir (q.sub m) i (low _ m))
    let u := cut x (p i).height
    have hu : u ∈ pool p := mem_iUnion.mpr ⟨i,project hx le_rfl⟩
    have sz : #(insert u q.nodes : Set _) < θ :=
      (mk_union_le {u} q.nodes).trans_lt (add_lt_of_lt reg.aleph0_le
        (by rw [mk_singleton]; exact one_lt_aleph0.trans_le reg.aleph0_le) q.small)
    have all : ∀ s ∈ insert u q.nodes, Fits x s := by
      rintro s (rfl|m)
      · exact fits_cut _ _
      · exact fit _ m
    exact ⟨⟨_,insert_subset_iff.mpr ⟨hu,q.sub⟩,sz,chain_of_fits all⟩,
      subset_insert _ _,u,mem_insert _ _,rfl⟩
  push Not at low
  obtain ⟨s,hs,hi⟩ := low
  let u := cut s.bits (p i).height
  have su : s ≤ u := ⟨hi.le,rfl⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (q.sub hs)
  have hu : u ∈ pool p := mem_iUnion.mpr ⟨j,downward hj su⟩
  have sz : #(insert u q.nodes : Set _) < θ :=
    (mk_union_le {u} q.nodes).trans_lt (add_lt_of_lt reg.aleph0_le
      (by rw [mk_singleton]; exact one_lt_aleph0.trans_le reg.aleph0_le) q.small)
  have all : ∀ v ∈ insert u q.nodes, Fits (unionPath q.nodes) v := by
    rintro v (rfl|m)
    · exact (q.chain.through hs).down su
    · exact q.chain.through m
  exact ⟨⟨_,insert_subset_iff.mpr ⟨hu,q.sub⟩,sz,chain_of_fits all⟩,
    subset_insert _ _,u,mem_insert _ _,rfl⟩

def Path (x : Set (Index ρ)) := ∀ i, cut x (p i).height ∈ (p i).body

theorem continue_request [Nonempty I] (reg : θ.IsRegular) (sz : #I ≤ θ)
    (q : Request θ (pool p)) :
    ∃ x, Path p x ∧ ∀ s ∈ q.nodes, Fits x s := by
  classical
  obtain ⟨g⟩ : Nonempty (I ↪ Index θ) :=
    (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  let f := Function.invFun g
  let E (j : Index θ) (r : Request θ (pool p)) := ∃ s ∈ r.nodes, s.ht = (p (f j)).height
  obtain ⟨r,dec,good⟩ := (Request.closed reg).sequence q E
    (fun j a _ => reach_request p dir reg (f j) a)
  let v := ⋃ i, (r i).nodes
  have pair : Directed (· ⊆ ·) (fun i => (r i).nodes) :=
    fun i j => ⟨max i j,dec (le_max_left _ _),dec (le_max_right _ _)⟩
  have h : Chain v := chain_union _ (fun i => (r i).chain) pair
  refine ⟨unionPath v,?_,?_⟩
  · intro i
    obtain ⟨s,hs,eq⟩ := (good (g i)).2
    rw [show f (g i) = i from Function.leftInverse_invFun g.injective i] at eq
    have a := h.through (mem_iUnion.mpr ⟨g i,hs⟩)
    rw [← eq,a.eq]
    exact mem_at p dir ((r _).sub hs) i eq.le
  · intro s hs
    obtain ⟨i⟩ := ‹Nonempty I›
    exact h.through (mem_iUnion.mpr ⟨g i,(good _).1 hs⟩)

end Approx
end Continuum.Sealing
end
