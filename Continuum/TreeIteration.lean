module

public import Continuum.LevelMaps
public import Continuum.Nodes

/-! # Decided conditions for a finite-support iteration of choices of trees

In the ground of the base forcing P, use pairs (level, number) for the nodes
on the numbered levels. The node order itself may be a P-name. A positive
term for a side is a condition in the strict prefix. Negative decisions
exclude every such term. Only the node actually selected is recorded.
-/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Set SmallName Value

abbrev Point := Mu × ℕ

/-- The order on numbered levels, with the two normality clauses given
in forcing form. For a ground tree these values are constant. -/
structure Tree (P : Type) [Preorder P] where
  rel : Point → Point → Value P
  refl : ∀ p x, (rel x x).atCond p
  trans : ∀ {p x y z}, (rel x y).atCond p → (rel y z).atCond p → (rel x z).atCond p
  unique : ∀ {p x γ n m}, (rel x (γ,n)).atCond p → (rel x (γ,m)).atCond p → n = m
  linear : ∀ {p x y z}, (rel x y).atCond p → (rel x z).atCond p → z.1 ≤ y.1 →
    (rel y z).atCond p
  normal : ∀ p x (γ : Mu), x.1 ≤ γ → ∃ q ≤ p, ∃ n, (rel (γ,n) x).atCond q
  previous : ∀ p x (γ : Mu), γ ≤ x.1 → ∃ q ≤ p, ∃ n, (rel x (γ,n)).atCond q

variable {P I : Type} [Preorder P]
abbrev Trees (P I : Type) [Preorder P] := I → Bool → Tree P

structure Raw (T : Trees P I) where
  base : P
  supp : Set I
  fin : supp.Finite
  side : I → Bool
  node : I → Point

variable {T : Trees P I}

namespace Raw

def Extends (a b : Raw T) (i : I) : Prop :=
  a.side i = b.side i ∧ ((T i (b.side i)).rel (a.node i) (b.node i)).atCond a.base

instance : Preorder (Raw T) where
  le a b := a.base ≤ b.base ∧ b.supp ⊆ a.supp ∧ ∀ i ∈ b.supp, a.Extends b i
  le_refl p := ⟨le_rfl,Subset.rfl,fun i _ => ⟨rfl,(T i _).refl _ _⟩⟩
  le_trans a b c h k := by
    refine ⟨h.1.trans k.1,k.2.1.trans h.2.1,?_⟩
    intro i hi
    obtain ⟨ab,u⟩ := h.2.2 i (k.2.1 hi)
    obtain ⟨bc,v⟩ := k.2.2 i hi
    rw [bc] at u
    exact ⟨ab.trans bc,(T i _).trans u (Value.down _ h.1 v)⟩

def empty (T : Trees P I) (p : P) : Raw T :=
  ⟨p,∅,finite_empty,fun _ => false,fun _ => (Labels.zero,0)⟩

def restrict (a : Raw T) (s : Set I) : Raw T :=
  { a with supp := a.supp ∩ s, fin := a.fin.inter_of_left _ }

theorem below_restrict (a : Raw T) (s : Set I) : a ≤ a.restrict s :=
  ⟨le_rfl,inter_subset_left,fun i _ => ⟨rfl,(T i _).refl _ _⟩⟩

theorem restrict_le {a b : Raw T} (h : a ≤ b) {s : Set I} (sub : b.supp ⊆ s) :
    a.restrict s ≤ b :=
  ⟨h.1,subset_inter h.2.1 sub,h.2.2⟩

theorem restrict_mono {a b : Raw T} (h : a ≤ b) (s : Set I) :
    a.restrict s ≤ b.restrict s :=
  restrict_le (h.trans (below_restrict b _)) inter_subset_right

theorem strengthen {a : Raw T} {p : P} (h : p ≤ a.base) : { a with base := p } ≤ a :=
  ⟨h,Subset.rfl,fun i _ => ⟨rfl,(T i _).refl _ _⟩⟩

end Raw

variable [LinearOrder I]
abbrev Rules (T : Trees P I) := I → Set (Raw T)

/-- A positive term may be used only when the earlier restriction extends it. -/
def Decides (S : Rules T) (i : I) (a : Raw T) (v : Bool) : Prop :=
  if v then ∃ t ∈ S i, a ≤ t else ∀ t ∈ S i, ¬ Compatible a t

def Valid (S : Rules T) (a : Raw T) : Prop :=
  ∀ i ∈ a.supp, Decides S i (a.restrict (Iio i)) (a.side i)

structure Plan (T : Trees P I) [LinearOrder I] where
  terms : Rules T
  earlier : ∀ i, ∀ a ∈ terms i, a.supp ⊆ Iio i
  legal : ∀ i, ∀ a ∈ terms i, Valid terms a

variable {S : Rules T} {a b : Raw T} {i : I} {v w : Bool}

omit [LinearOrder I] in
theorem Decides.mono (d : Decides S i a v) (h : b ≤ a) : Decides S i b v := by
  cases v
  · intro t ht co
    obtain ⟨r,u,l⟩ := co
    exact d _ ht ⟨r,u.trans h,l⟩
  · obtain ⟨t,ht,l⟩ := d
    exact ⟨t,ht,h.trans l⟩

omit [LinearOrder I] in
theorem Decides.unique (d : Decides S i a v) (e : Decides S i a w) : v = w := by
  cases v <;> cases w
  · rfl
  · obtain ⟨t,ht,l⟩ := e
    exact (d t ht ⟨a,le_rfl,l⟩).elim
  · obtain ⟨t,ht,l⟩ := d
    exact (e t ht ⟨a,le_rfl,l⟩).elim
  · rfl

theorem Valid.inherit_at (h : Valid S a) (le : b ≤ a) (hi : i ∈ a.supp) :
    Decides S i (b.restrict (Iio i)) (b.side i) := by
  rw [(le.2.2 i hi).1]
  exact (h i hi).mono (Raw.restrict_mono le _)

theorem Valid.shrink (h : Valid S a) (le : b ≤ a) (sub : b.supp ⊆ a.supp) :
    Valid S b := fun _ hi => h.inherit_at le (sub hi)

theorem Valid.cut (h : Valid S a) (i : I) : Valid S (a.restrict (Iio i)) := by
  intro j hj
  have l : (a.restrict (Iio i)).restrict (Iio j) ≤ a.restrict (Iio j) :=
    ⟨le_rfl,fun k hk => ⟨⟨hk.1,lt_trans hk.2 hj.2⟩,hk.2⟩,
      fun k _ => ⟨rfl,(T k _).refl _ _⟩⟩
  exact (h j hj.1).mono l

/-- Compatibility can be tested before imposing legality. Drop every
extraneous coordinate of a raw lower bound. -/
theorem Valid.joint (ha : Valid S a) (hb : Valid S b) (co : Compatible a b) :
    ∃ r ≤ a, r ≤ b ∧ Valid S r ∧ r.supp ⊆ a.supp ∪ b.supp := by
  obtain ⟨x,u,v⟩ := co
  let r := x.restrict (a.supp ∪ b.supp)
  have ra : r ≤ a := Raw.restrict_le u subset_union_left
  have rb : r ≤ b := Raw.restrict_le v subset_union_right
  refine ⟨r,ra,rb,?_,inter_subset_right⟩
  intro i hi
  rcases hi.2 with m|m
  · exact ha.inherit_at ra m
  · exact hb.inherit_at rb m

namespace Plan
variable (D : Plan T)

abbrev Cond := {a : Raw T // Valid D.terms a}

def start (p : P) : D.Cond := ⟨Raw.empty T p, fun i hi => (notMem_empty i hi).elim⟩

instance [Nonempty P] : Nonempty D.Cond := ⟨D.start (Classical.arbitrary P)⟩

theorem decide (h : Valid D.terms a) (i : I) :
    ∃ r ≤ a.restrict (Iio i), Valid D.terms r ∧ r.supp ⊆ Iio i ∧
      ∃ v, Decides D.terms i r v := by
  by_cases yes : ∃ t ∈ D.terms i, Compatible (a.restrict (Iio i)) t
  · obtain ⟨t,ht,co⟩ := yes
    obtain ⟨r,u,v,g,s⟩ := (h.cut i).joint (D.legal i t ht) co
    exact ⟨r,u,g,s.trans (union_subset inter_subset_right (D.earlier i t ht)),true,t,ht,v⟩
  · exact ⟨_,le_rfl,h.cut i,inter_subset_right,false,fun t ht co => yes ⟨t,ht,co⟩⟩

/-- Insert a node at an unused coordinate, deciding its side with a
prefix extension. No additional coordinate at or above i is introduced. -/
theorem insert_node (p : D.Cond) (i : I) (fresh : i ∉ p.val.supp) (x : Point) :
    ∃ q ≤ p, i ∈ q.val.supp ∧ q.val.node i = x ∧
      ∀ j, i < j → j ∈ q.val.supp → j ∈ p.val.supp := by
  classical
  obtain ⟨r,le,g,s,v,d⟩ := D.decide p.property i
  let a := p.val
  let b : Raw T := {
    base := r.base
    supp := insert i (r.supp ∪ a.supp)
    fin := (r.fin.union a.fin).insert _
    side j := if j < i then r.side j else if j = i then v else a.side j
    node j := if j < i then r.node j else if j = i then x else a.node j }
  have br : b ≤ r := by
    refine ⟨le_rfl,fun j hj => Or.inr (Or.inl hj),?_⟩
    intro j hj
    have lt : j < i := s hj
    simpa only [Raw.Extends,b,ite_eq_left lt,true_and] using
      (show ((T j (r.side j)).rel (r.node j) (r.node j)).atCond r.base from (T j _).refl _ _)
  have ba : b ≤ a := by
    refine ⟨le.1,fun j hj => Or.inr (Or.inr hj),?_⟩
    intro j hj
    by_cases lt : j < i
    · exact (show b ≤ a.restrict (Iio i) from br.trans le).2.2 j ⟨hj,lt⟩
    have ne : j ≠ i := fun e => fresh (e ▸ hj)
    simp only [Raw.Extends,b,ite_eq_right lt,ite_eq_right ne,true_and]
    exact (T j _).refl _ _
  have valid : Valid D.terms b := by
    intro j hj
    rcases hj with e|hr|ha
    · change j = i at e
      subst j
      rw [show b.side i = v by simp [b]]
      exact d.mono (Raw.restrict_le br s)
    · exact g.inherit_at br hr
    · exact p.property.inherit_at ba ha
  refine ⟨⟨b,valid⟩,ba,mem_insert _ _,by simp [b],?_⟩
  intro j lt hj
  rcases hj with e|hr|ha
  · exact (lt.ne' e).elim
  · exact (lt.asymm (s hr)).elim
  · exact ha

/-- Projection to the initial forcing. -/
def initial : Projection D.Cond P where
  proj p := p.val.base
  mono _ _ le := le.1
  lift p u le := by
    have l := Raw.strengthen le
    exact ⟨⟨_,p.property.shrink l Subset.rfl⟩,l,le_rfl⟩

end Plan
end Continuum.Iteration
end
