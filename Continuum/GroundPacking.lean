import Continuum.ProjectionPacking

/-! # Packing the chosen and reserved trees with the finite part of the order -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Test Preparation Exclusion Tags LevelTree

variable {B : Set Mu} {X I J : Type} [LinearOrder I] {L : J → LevelTree ℵ₁}
    {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J} {u : Set J}
    {D : Plan (groundTrees (WithCohen B X) e pick)}

abbrev Bundle (B : Set Mu) (X I : Type) (L : J → LevelTree ℵ₁) :=
  ((FinitePart (A.VertexSet B) × Cohen X Bool) × Cohen I Bool) × Iteration.Raw.Full L

omit [LinearOrder I] in
theorem bundle_cc (indep : Independent ℵ₀ L) : ChainCondition ℵ₁ (Bundle B X I L) :=
  PairKnaster.product_cc (PairKnaster.prod (PairKnaster.prod Q.pairKnaster Cohen.pairKnaster) Cohen.pairKnaster)
    (LevelTree.Product.cc isRegular_aleph0 Delta.finite_roots succ_aleph0 indep)

def bundle (p : D.Cond) (away : p.val.avoids u) (small : u.Finite) (z : Slice L u) :
    Bundle B X I L :=
  (((p.val.base.1.part,p.val.base.2),p.val.bits),(p.val.pack away small z).choose)

theorem bundle_joint {p q : D.Cond} {away : p.val.avoids u} {free : q.val.avoids u}
    {small : u.Finite} {x y : Slice L u}
    (co : Compatible (bundle p away small x) (bundle q free small y))
    {a : A.SplitOrder B} (ap : a ≤ p.val.base.1.first) (aq : a ≤ q.val.base.1.first) :
    Compatible x y ∧ ∃ r : D.Cond, r ≤ p ∧ r ≤ q ∧ r.val.base.1.first ≤ a ∧
      r.val.supp ⊆ p.val.supp ∪ q.val.supp := by
  obtain ⟨⟨⟨⟨b,c⟩,d⟩,w⟩,⟨⟨⟨bp,cp⟩,dp⟩,wp⟩,⟨⟨⟨bq,cq⟩,dq⟩,wq⟩⟩ := co
  obtain ⟨used,extra⟩ := (p.val.pack away small x).choose_spec
  obtain ⟨used',extra'⟩ := (q.val.pack free small y).choose_spec
  refine ⟨⟨fun k => w.val k.val,fun k => ?_,fun k => ?_⟩,?_⟩
  · exact (wp.2 _ (extra k).1).trans_eq (extra k).2
  · exact (wq.2 _ (extra' k).1).trans_eq (extra' k).2
  let s : WithCohen B X := (⟨a,b⟩,c)
  have sp : s ≤ p.val.base := ⟨⟨ap,extension_min bp a⟩,cp⟩
  have sq : s ≤ q.val.base := ⟨⟨aq,extension_min bq a⟩,cq⟩
  have l := Iteration.Raw.strengthen sp
  have k := Iteration.Raw.strengthen sq
  have bits : Compatible p.val.bits q.val.bits := ⟨d,dp,dq⟩
  have raw : Compatible (P := Iteration.Raw (groundTrees (WithCohen B X) e pick))
      {p.val with base := s} {q.val with base := s} := by
    refine Iteration.Raw.amalgamate ?_ ?_ ?_
    · exact ⟨s,le_rfl,le_rfl⟩
    · exact bits
    intro i hi
    have eq : q.val.chosen i = p.val.chosen i := by
      unfold Iteration.Raw.chosen
      rw [Iteration.Raw.agree bits i hi.1 hi.2]
    have t := (wp.2 _ (used i hi.1).1).trans_eq (used i hi.1).2
    have v := (wq.2 _ (used' i hi.2).1).trans_eq (used' i hi.2).2
    change ∃ z, (e (p.val.chosen i)).node z ≤ (e (p.val.chosen i)).node (p.val.node i) ∧
      (e (q.val.chosen i)).node z ≤ (e (q.val.chosen i)).node (q.val.node i)
    rw [eq] at v ⊢
    obtain ⟨z,hz⟩ := (e _).cofinal (w.val (p.val.chosen i))
    exact ⟨z,hz.trans t,hz.trans v⟩
  obtain ⟨r,h,g,ok,sub⟩ := (p.property.shrink l Subset.rfl).joint
    (q.property.shrink k Subset.rfl) raw
  exact ⟨⟨r,ok⟩,h.trans l,g.trans k,h.1.1.1,sub⟩



def firstProjection (D : Plan (groundTrees (WithCohen B X) e pick)) :=
  compose D.initial (toA B X)

theorem ground_quotient (D : Plan (groundTrees (WithCohen B X) e pick))
    (indep : Independent ℵ₀ L) : (firstProjection D).QuotientCC ℵ₁ := by
  let z : Slice L ∅ := fun j => (notMem_empty j.val j.property).elim
  let F (p : D.Cond) := bundle p (fun _ _ => notMem_empty _) finite_empty z
  have pack : Packs (firstProjection D) F := by
    intro p q co a ap aq
    obtain ⟨_,w,x,y,t,_⟩ := bundle_joint co ap aq
    exact ⟨w,x,y,t⟩
  exact pack.quotient A.shortClosed (bundle_cc indep)

variable {A₀ : Set I}

def firstBelow (p : D.Segment A₀) : Projection (Plan.Below p) (A.SplitOrder B) where
  proj r := r.val.val.val.base.1.first
  mono _ _ h := h.1.1.1
  lift r a l := by
    let x := r.val.val
    let s : WithCohen B X := (⟨a,x.val.base.1.part⟩,x.val.base.2)
    have le : s ≤ x.val.base := ⟨⟨l,extension_refl _ _⟩,le_rfl⟩
    have k := Iteration.Raw.strengthen le
    let y : D.Segment A₀ := ⟨⟨_,x.property.shrink k Subset.rfl⟩,r.val.property⟩
    have d : y ≤ r.val := k
    exact ⟨⟨y,d.trans r.property⟩,d,le_rfl⟩

theorem unused_products (p : D.Segment A₀) (indep : Independent ℵ₀ L)
    (sm : u.Finite) (unused : ∀ q : D.Segment A₀, q ≤ p → q.val.val.avoids u) :
    PreservesCC ℵ₁ (Plan.Below p) (Slice L u) := by
  let F (x : Plan.Below p × Slice L u) :=
    bundle x.1.val.val (unused _ x.1.property) sm x.2
  have pack : Packs (forgetRight (firstBelow p) (Slice L u)) F := by
    intro x y co a ax ay
    obtain ⟨⟨z,zx,zy⟩,w,h,k,t,sub⟩ := bundle_joint co ax ay
    let v : D.Segment A₀ :=
      ⟨w,sub.trans (union_subset x.1.val.property y.1.val.property)⟩
    have le : v ≤ x.1.val := h
    exact ⟨(⟨v,le.trans x.1.property⟩,z),⟨h,zx⟩,⟨k,zy⟩,t⟩
  exact pack.preserves A.shortClosed (bundle_cc indep)

end Continuum.Iteration.Prescribe
end
