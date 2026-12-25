module

public import Continuum.TreeIteration
public import Continuum.DenseProjection
public import Mathlib.Data.Finset.Max

/-! # The level projection for the iteration of tree choices -/

@[expose] public section
noncomputable section
namespace Continuum.Iteration.Plan
open Set BooleanTest

variable {P I : Type} [Preorder P] [LinearOrder I] {T : Trees P I} {D : Plan T}
variable {p q : D.Cond} {γ : Mu} {i : I} {n m : ℕ}

def Hit (γ : Mu) (p : D.Cond) (i : I) (n : ℕ) : Prop :=
  i ∈ p.val.supp ∧
    ((T i (p.val.side i)).rel (p.val.node i) (γ,n)).atCond p.val.base

theorem Hit.down (h : Hit γ p i n) (l : q ≤ p) : Hit γ q i n := by
  obtain ⟨eq,u⟩ := l.2.2 i h.1
  refine ⟨l.2.1 h.1,?_⟩
  rw [eq]
  exact (T i _).trans u (Value.down _ l.1 h.2)

theorem Hit.unique (h : Hit γ p i n) (k : Hit γ p i m) : n = m :=
  (T i _).unique h.2 k.2

theorem reach (p : D.Cond) (hi : i ∈ p.val.supp) (γ : Mu) :
    ∃ q ≤ p, q.val.supp = p.val.supp ∧ ∃ n, Hit γ q i n := by
  classical
  let U := T i (p.val.side i)
  rcases le_total γ (p.val.node i).1 with l|l
  · obtain ⟨r,rp,n,e⟩ := U.previous p.val.base _ _ l
    have le := Raw.strengthen rp
    exact ⟨⟨_,p.property.shrink le Subset.rfl⟩,le,rfl,n,hi,e⟩
  · obtain ⟨r,rp,n,e⟩ := U.normal p.val.base _ _ l
    let b : Raw T := {p.val with base := r, node := Function.update p.val.node i (γ,n)}
    have le : b ≤ p.val := by
      refine ⟨rp,Subset.rfl,fun j _ => ⟨rfl,?_⟩⟩
      by_cases h : j = i
      · subst j
        simpa [b,U] using e
      · simp only [b,Function.update_of_ne h]
        exact (T j _).refl _ _
    refine ⟨⟨b,p.property.shrink le Subset.rfl⟩,le,rfl,n,hi,?_⟩
    simp only [b,Function.update_self]
    exact (T i _).refl _ _

theorem reach_all (p : D.Cond) (γ : Mu) (s : Set I) (fin : s.Finite) (sub : s ⊆ p.val.supp) :
    ∃ q ≤ p, q.val.supp = p.val.supp ∧ ∀ i ∈ s, ∃ n, Hit γ q i n := by
  induction s,fin using Set.Finite.induction_on with
  | empty => exact ⟨p,le_rfl,rfl,by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨r,rp,eq,all⟩ := ih ((subset_insert i s).trans sub)
    obtain ⟨q,qr,eq',n,h⟩ := reach r (i := i) (eq.symm ▸ sub (mem_insert _ _)) γ
    refine ⟨q,qr.trans rp,eq'.trans eq,?_⟩
    intro j hj
    rcases hj with e|hj
    · subst j
      exact ⟨n,h⟩
    · obtain ⟨m,u⟩ := all j hj
      exact ⟨m,u.down qr⟩

abbrev Product (P I : Type) := P × Cohen I ℕ

def Records (γ : Mu) (p : D.Cond) (s : Product P I) : Prop :=
  s.1 = p.val.base ∧ s.2.supp = p.val.supp ∧
    ∀ i ∈ p.val.supp, ∃ n, s.2.val i = some n ∧ Hit γ p i n

theorem total (p : D.Cond) (γ : Mu) : ∃ q ≤ p, ∃ s, Records γ q s := by
  classical
  obtain ⟨q,qp,eq,h⟩ := reach_all p γ _ p.val.fin Subset.rfl
  rw [← eq] at h
  choose f ok using h
  let g := fun i => if hi : i ∈ q.val.supp then some (f i hi) else none
  have e : {i | g i ≠ none} = q.val.supp := by ext; simp [g]
  let c : Cohen I ℕ := ⟨g,e.symm ▸ q.val.fin⟩
  exact ⟨q,qp,(q.val.base,c),rfl,e,fun i hi => ⟨_,by simp [c,g,hi],ok i hi⟩⟩

variable {s t : Product P I}

theorem Records.mono (h : Records γ p s) (k : Records γ q t) (l : q ≤ p) : t ≤ s := by
  refine ⟨by rw [k.1,h.1]; exact l.1,?_⟩
  intro i hi
  rw [h.2.1] at hi
  obtain ⟨n,e,u⟩ := h.2.2 _ hi
  obtain ⟨m,f,v⟩ := k.2.2 _ (l.2.1 hi)
  rw [e,f,v.unique (u.down l)]

/-- Start with the least fresh coordinate. The prefix needed to decide
its side cannot occupy any of the remaining requested coordinates. -/
theorem fill (p : D.Cond) (γ : Mu) (f : I → ℕ) (a : Finset I)
    (free : ∀ i ∈ a, i ∉ p.val.supp) :
    ∃ q ≤ p, ∀ i ∈ a, Hit γ q i (f i) := by
  induction a using Finset.induction_on_min generalizing p with
  | empty => exact ⟨p,le_rfl,by simp⟩
  | insert i a first ih =>
    obtain ⟨r,rp,hi,e,tail⟩ := D.insert_node p i (free i (Finset.mem_insert_self ..)) (γ,f i)
    have hit : Hit γ r i (f i) := ⟨hi,by rw [e]; exact (T i _).refl _ _⟩
    obtain ⟨q,qr,all⟩ := ih r fun j hj hj' =>
      free j (Finset.mem_insert_of_mem hj) (tail j (first j hj) hj')
    refine ⟨q,qr.trans rp,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hit.down qr
    · exact all j hj

theorem lift (h : Records γ p s) (t : Product P I) (l : t ≤ s) :
    ∃ q ≤ p, ∃ u ≤ t, Records γ q u := by
  classical
  have le : t.1 ≤ p.val.base := l.1.trans_eq h.1
  have ll := Raw.strengthen le
  let b : D.Cond := ⟨_,p.property.shrink ll Subset.rfl⟩
  let f := fun i => (t.2.val i).getD 0
  have vals (i) (hi : i ∈ t.2.supp) : t.2.val i = some (f i) := by
    unfold f
    cases e : t.2.val i with
    | none => exact (hi e).elim
    | some => rfl
  have a : (t.2.supp \ p.val.supp).Finite := t.2.fin.sdiff
  obtain ⟨r,rb,hit⟩ := fill b γ f a.toFinset fun i hi => (a.mem_toFinset.mp hi).2
  obtain ⟨q,qr,u,g⟩ := total r γ
  have qp : q ≤ p := qr.trans (rb.trans (show b ≤ p from ll))
  refine ⟨q,qp,u,⟨g.1.le.trans (qr.trans rb).1,?_⟩,g⟩
  intro i hi
  have v : Hit γ q i (f i) := by
    by_cases hp : i ∈ p.val.supp
    · obtain ⟨n,e,hn⟩ := h.2.2 _ hp
      have e' : t.2.val i = some n := (l.2 i (h.2.1.symm ▸ hp)).trans e
      rw [Option.some.inj ((vals _ hi).symm.trans e')]
      exact hn.down qp
    · exact (hit _ (a.mem_toFinset.mpr ⟨hi,hp⟩)).down qr
  obtain ⟨m,em,hm⟩ := g.2.2 i v.1
  rw [em,hm.unique v,vals _ hi]

def projection (D : Plan T) (γ : Mu) : DenseProjection D.Cond (Product P I) where
  graph := Records γ
  total p := total p γ
  mono u v := v.mono u
  lift h := lift h

theorem prescribe (D : Plan T) (γ : Mu) (t : Product P I) :
    ∃ q : D.Cond, ∃ u ≤ t, Records γ q u := by
  have h : Records γ (D.start t.1) (t.1,⊤) := ⟨rfl,by ext; simp [Cohen.supp,start,Raw.empty]; rfl,fun i hi => (notMem_empty i hi).elim⟩
  obtain ⟨q,_,u,l,g⟩ := lift h t ⟨le_rfl,le_top⟩
  exact ⟨q,u,l,g⟩

/-- Every dense subset of the product can be met, allowing a further
strengthening of its member. This works for each level separately. -/
theorem generic (D : Plan T) (γ : Mu) (A : Set (Product P I))
    (dense : ∀ s, ∃ t ≤ s, t ∈ A) (p : D.Cond) :
    ∃ q ≤ p, ∃ t ∈ A, ∃ u ≤ t, Records γ q u := by
  obtain ⟨r,rp,s,g⟩ := total p γ
  obtain ⟨t,l,ht⟩ := dense s
  obtain ⟨q,qr,u,le,e⟩ := lift g t l
  exact ⟨q,qr.trans rp,t,ht,u,le,e⟩

variable [WellFoundedLT I]

/-- One condition needs only its own node heights. To compare a new
condition with it, recover agreement of the sides from the *preceding*
comparison. The supporting decisions for the old sides are already
encoded by that prefix. The two projected full conditions need not be
compatible above γ. -/
theorem reflect (a : D.Cond) (high : ∀ i ∈ a.val.supp, (a.val.node i).1 ≤ γ)
    (g : Records γ p s) (e : Records γ q t) (l : t ≤ s) (pa : p ≤ a) :
    q ≤ a := by
  have qp : q.val.base ≤ p.val.base := e.1.ge.trans (l.1.trans_eq g.1)
  have sub : p.val.supp ⊆ q.val.supp := by
    rw [← g.2.1,← e.2.1]
    intro i hi
    change t.2.val i ≠ none
    rw [l.2 i hi]
    exact hi
  have qa := qp.trans pa.1
  have dom := pa.2.1.trans sub
  refine ⟨qa,dom,?_⟩
  intro i
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    intro hi
    have prior : q.val.restrict (Iio i) ≤ a.val.restrict (Iio i) :=
      ⟨qa,fun _ hj => ⟨dom hj.1,hj.2⟩,fun j hj => ih j hj.2 hj.1⟩
    have side := (q.property i (dom hi)).unique ((a.property i hi).mono prior)
    obtain ⟨n,en,hn⟩ := g.2.2 i (pa.2.1 hi)
    obtain ⟨m,em,hm⟩ := e.2.2 i (dom hi)
    have eq : m = n := Option.some.inj (em.symm.trans
      ((l.2 i (g.2.1.symm ▸ (pa.2.1 hi))).trans en))
    obtain ⟨sp,old⟩ := pa.2.2 i hi
    have hpn := hn.2
    have hqm := hm.2
    rw [sp] at hpn
    rw [side,eq] at hqm
    have back := (T i _).linear hpn old (high _ hi)
    exact ⟨side,(T i _).trans hqm (Value.down _ qp back)⟩

theorem eventual (a : D.Cond) :
    ∃ δ : Mu, ∀ γ ≥ δ, ∃ b, (D.projection γ).hom b = Value.cone a := by
  obtain ⟨δ,h⟩ := bound_mu (a.val.fin.countable.image (fun i => (a.val.node i).1))
  refine ⟨δ,fun γ ge => (D.projection γ).cone_range a ?_⟩
  exact fun g e l pa => reflect a (fun i hi => (h _ ⟨i,hi,rfl⟩).le.trans ge) g e l pa

def levels (D : Plan T) : Levels (Product P I) D.Cond where
  read γ := (D.projection γ).hom
  faithful γ := (D.projection γ).faithful (D.prescribe γ)
  eventual := eventual

end Continuum.Iteration.Plan
end
