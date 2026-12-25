module

public import Continuum.ProductCriterion

/-! # Adjusting one current power set by partial functions

The forcing at ν uses its current power set as the target. Every Boolean
subset name becomes a fixed old subset on a stronger cone, and a fresh
argument can be assigned that value there.
-/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value

variable {ν ρ : Cardinal.{0}} {P I : Type} [Preorder P]

/-- No new subsets of any smaller ground set, in Boolean forcing form. -/
theorem decide_subset (reg : RegularHeight ρ) (cl : ShortClosed ρ P) (small : #I < ρ) (X : I → Value P) (p : P) :
    ∃ q ≤ p, ∃ s : Set I, ∀ i, ∀ r ≤ q, (X i).atCond r ↔ i ∈ s := by
  obtain ⟨e⟩ := (le_def _ _).mp (small.le.trans_eq (mk_ord_toType _).symm)
  let D (a : Index ρ) (q : P) := ∀ i, e i = a → (X i).atCond q ∨ (X i).no.atCond q
  have dense (a q) (_ : q ≤ p) : ∃ r ≤ q, D a r := by
    by_cases hit : ∃ i, e i = a
    · obtain ⟨i,rfl⟩ := hit
      obtain ⟨r,l,d⟩ := (X i).casesAt q
      exact ⟨r,l,fun j eq => (e.injective eq).symm ▸ d⟩
    · exact ⟨q,le_rfl,fun i eq => (hit ⟨i,eq⟩).elim⟩
  obtain ⟨f,anti,ok⟩ := cl.sequence p D dense
  obtain ⟨a,ha⟩ := reg.strict_bound small e
  refine ⟨f a,(ok a).1,{i | (X i).atCond (f a)},fun i r l => ⟨?_,(X i).down l⟩⟩
  intro m
  rcases (ok (e i)).2 i rfl with u|u
  · exact (X i).down (anti (ha i).le) u
  · exact (u r (l.trans (anti (ha i).le)) m).elim

structure Adjust (ν : Cardinal.{0}) where
  graph : Set (Next ν × Set (Index ν))
  small : #graph < Order.succ ν
  single : ∀ {i x y}, (i,x) ∈ graph → (i,y) ∈ graph → x = y

namespace Adjust

instance : Preorder (Adjust ν) := Preorder.lift fun p => OrderDual.toDual p.graph

instance : OrderTop (Adjust ν) where
  top := ⟨∅,by rw [mk_eq_zero _]; exact (zero_le.trans_lt (Order.lt_succ ν)),by simp⟩
  le_top _ := empty_subset _

theorem closed (inf : ℵ₀ ≤ ν) : ShortClosed (Order.succ ν) (Adjust ν) := by
  intro a p anti
  let g := ⋃ i, (p i).graph
  have sz : #g < Order.succ ν :=
    (card_iUnion_lt_iff_forall_of_isRegular (isRegular_succ inf) (Index.small a)).mpr
      fun i => (p i).small
  have fn : ∀ {i x y}, (i,x) ∈ g → (i,y) ∈ g → x = y := by
    intro i x y u v
    obtain ⟨j,hj⟩ := mem_iUnion.mp u
    obtain ⟨k,hk⟩ := mem_iUnion.mp v
    obtain ⟨m,l,r⟩ := anti.directed_ge j k
    exact (p m).single (l hj) (r hk)
  exact ⟨⟨g,sz,fn⟩,fun i => subset_iUnion (fun j => (p j).graph) i⟩

variable (inf : ℵ₀ ≤ ν)
include inf

theorem add (p : Adjust ν) (i : Next ν) (fresh : ∀ x, (i,x) ∉ p.graph) (x : Set (Index ν)) :
    ∃ q ≤ p, (i,x) ∈ q.graph := by
  let g := {(i,x)} ∪ p.graph
  have high := inf.trans_lt (Order.lt_succ ν)
  have small : #g < Order.succ ν := (mk_union_le _ _).trans_lt
    (add_lt_of_lt high.le (by rw [mk_singleton]; exact one_lt_aleph0.trans high) p.small)
  refine ⟨⟨g,small,?_⟩,subset_union_right,Or.inl rfl⟩
  intro j a b h k
  rcases h with h|h <;> rcases k with k|k
  · exact congrArg Prod.snd ((mem_singleton_iff.mp h).trans (mem_singleton_iff.mp k).symm)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h)
    exact (fresh _ k).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp k)
    exact (fresh _ h).elim
  · exact p.single h k

theorem total (p : Adjust ν) (i : Next ν) :
    ∃ q ≤ p, ∃ x, (i,x) ∈ q.graph := by
  by_cases h : ∃ x, (i,x) ∈ p.graph
  · exact ⟨p,le_rfl,h⟩
  push Not at h
  obtain ⟨q,l,m⟩ := add inf p i h ∅
  exact ⟨q,l,_,m⟩

theorem hit (p : Adjust ν) (s : Set (Index ν)) :
    ∃ q ≤ p, ∃ i, (i,s) ∈ q.graph := by
  have ex : ∃ i, ∀ x, (i,x) ∉ p.graph := by
    by_contra! all
    choose x hx using all
    let f : Next ν → p.graph := fun i => ⟨(i,x i),hx i⟩
    have inj : Function.Injective f := fun _ _ h => congrArg (fun a => a.val.1) h
    exact p.small.not_ge ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))
  obtain ⟨i,h⟩ := ex
  obtain ⟨q,l,m⟩ := add inf p i h s
  exact ⟨q,l,i,m⟩

omit inf in
def bit (i : Next ν) (k : Index ν) : Value (Adjust ν) :=
  close fun p => ∃ s, (i,s) ∈ p.graph ∧ k ∈ s

omit inf in
theorem bit_iff {p : Adjust ν} {i s} (m : (i,s) ∈ p.graph) (k) :
    (bit i k).atCond p ↔ k ∈ s := by
  constructor
  · intro h
    obtain ⟨q,l,t,n,u⟩ := h p le_rfl
    exact q.single n (l m) ▸ u
  · exact fun h q l => ⟨q,le_rfl,s,l m,h⟩

theorem onto (X : Index ν → Value (Adjust ν)) (p : Adjust ν) :
    ∃ q ≤ p, ∃ i : Next ν, ∀ k, ∀ r ≤ q, (bit i k).atCond r ↔ (X k).atCond r := by
  have reg : RegularHeight (Order.succ ν) :=
    ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  obtain ⟨v,l,s,h⟩ := decide_subset reg (closed inf)
    ((mk_ord_toType _).trans_lt (Order.lt_succ ν)) X p
  obtain ⟨q,a,i,m⟩ := hit inf v s
  exact ⟨q,a.trans l,i,fun k r b => (bit_iff (b m) k).trans (h k r (b.trans a)).symm⟩

end Continuum.Preparation.Adjust
end
