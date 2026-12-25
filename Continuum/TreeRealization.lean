module

public import Continuum.GenericTrees

/-! # The ordinal tree determined by the decided initial segments -/

@[expose] public section
noncomputable section
namespace Continuum.Sealing
open Cardinal Set Stem

variable {θ ρ : Cardinal.{0}} {I : Type} {A : Arithmetic θ ρ}

def Arithmetic.code (A : Arithmetic θ ρ) : Stem ρ ↪ Index ρ :=
  Classical.choice ((le_def _ _).mp (A.stems.trans_eq (mk_ord_toType _).symm))

/-- This only refers to bounded initial segments, decided by J.initial. -/
structure Realization (A : Arithmetic θ ρ) where
  nodes : Set (Stem ρ)
  initial : ∀ h, ∃ a : Approx θ ρ, h ≤ a.height ∧
    ∀ s : Stem ρ, s.ht ≤ h → (s ∈ nodes ↔ s ∈ a.body)

namespace Realization
variable (S : Realization A) {s t : Stem ρ}

theorem down (m : s ∈ S.nodes) (l : s ≤ t) : t ∈ S.nodes := by
  obtain ⟨a,_,f⟩ := S.initial s.ht
  exact (f t l.1).mpr (Approx.downward ((f _ le_rfl).mp m) l)

theorem above (m : s ∈ S.nodes) {h} (l : s.ht ≤ h) :
    ∃ t ∈ S.nodes, t.ht = h ∧ t ≤ s := by
  obtain ⟨a,k,f⟩ := S.initial h
  obtain ⟨t,ht,e,u⟩ := Approx.extend ((f _ l).mp m) l k
  exact ⟨t,(f _ e.le).mpr ht,e,u⟩

theorem split (m : s ∈ S.nodes) {h} (l : s.ht < h) :
    ∃ t ∈ S.nodes, ∃ v ∈ S.nodes, t ≤ s ∧ v ≤ s ∧ t ≠ v ∧ t.ht = h ∧ v.ht = h := by
  obtain ⟨a,k,f⟩ := S.initial h
  obtain ⟨_,x,hx,fx⟩ := (f _ l.le).mp m
  obtain ⟨y,hy,g,d⟩ := a.split x hx s.ht (l.trans_le k)
  have fy := fx.lower g le_rfl
  refine ⟨_,(f _ le_rfl).mpr (Approx.project hx k),_,
    (f _ le_rfl).mpr (Approx.project hy k),fx.above l.le,fy.above l.le,?_,rfl,rfl⟩
  intro eq
  have e : s.ht ∈ x ↔ s.ht ∈ y := by
    simpa [cut,l] using Set.ext_iff.mp (congrArg bits eq) s.ht
  exact (iff_not_self (e.trans d))

def level (h : Index ρ) := {v | ∃ s ∈ S.nodes, s.ht = h ∧ A.code s = v}

def pred (x y : Index ρ) := ∃ s ∈ S.nodes, ∃ t ∈ S.nodes,
  A.code s = x ∧ A.code t = y ∧ s.ht < t.ht ∧ t ≤ s

theorem mem {h} (m : s ∈ S.nodes) (e : s.ht = h) : A.code s ∈ S.level h :=
  ⟨s,m,e,rfl⟩

theorem height {h} (m : A.code s ∈ S.level h) : s.ht = h := by
  obtain ⟨_,_,e,b⟩ := m
  rwa [← A.code.injective b]

theorem rel (m : S.pred (A.code s) (A.code t)) : s.ht < t.ht ∧ t ≤ s := by
  obtain ⟨_,_,_,_,e,b,l⟩ := m
  rwa [← A.code.injective e,← A.code.injective b]

def tree : LevelTree ρ where
  level := S.level
  pred := S.pred
  onto h := by
    obtain ⟨a,l,f⟩ := S.initial h
    obtain ⟨x,hx⟩ := a.inhabited
    exact ⟨_,S.mem ((f _ le_rfl).mpr (Approx.project hx l)) rfl⟩
  disjoint := by
    rintro i j _ ⟨s,_,e,rfl⟩ m
    exact e.symm.trans (S.height m)
  typed := by
    rintro _ _ ⟨s,m,t,n,rfl,rfl,l,_⟩
    exact ⟨_,_,S.mem m rfl,S.mem n rfl,l⟩
  trans := by
    rintro _ _ _ ⟨s,m,t,_,rfl,rfl,h,l⟩ ⟨b,_,v,n,e,rfl,k,d⟩
    obtain rfl := A.code.injective e
    exact ⟨_,m,_,n,rfl,rfl,h.trans k,d.trans l⟩
  previous := by
    rintro i j _ l ⟨s,m,rfl,rfl⟩
    let t := cut s.bits i
    have le : s ≤ t := ⟨l.le,rfl⟩
    have n := S.down m le
    refine ⟨A.code t,⟨S.mem n rfl,t,n,s,m,rfl,rfl,l,le⟩,?_⟩
    rintro _ ⟨⟨v,_,e,rfl⟩,p⟩
    exact congrArg A.code (same ⟨s,(S.rel p).2,le⟩ e)
  linear := by
    rintro _ _ _ ⟨s,m,t,_,rfl,rfl,_,l⟩ ⟨v,n,b,_,rfl,e,_,k⟩
    obtain rfl := A.code.injective e
    rcases lt_trichotomy s.ht v.ht with h|h|h
    · exact Or.inl ⟨_,m,_,n,rfl,rfl,h,l.2.compare k.2 h.le⟩
    · exact Or.inr (Or.inl (congrArg A.code (same ⟨_,l,k⟩ h)))
    · exact Or.inr (Or.inr ⟨_,n,_,m,rfl,rfl,h,k.2.compare l.2 h.le⟩)

theorem width (h : Index ρ) : #(S.tree.level h) ≤ θ := by
  obtain ⟨a,l,f⟩ := S.initial h
  have sub : S.tree.level h ⊆ A.code '' a.body := by
    rintro _ ⟨s,m,e,rfl⟩
    exact mem_image_of_mem _ ((f _ e.le).mp m)
  exact (mk_le_mk_of_subset sub).trans (mk_image_le.trans (a.body_size A.reg A.eq))

def encode (s : S.nodes) : S.tree.Node := ⟨_,_,S.mem s.property rfl⟩

theorem onto : Function.Surjective S.encode := by
  rintro ⟨_,_,s,m,rfl,rfl⟩
  exact ⟨⟨s,m⟩,rfl⟩

theorem le_iff {s t : S.nodes} : S.encode s ≤ S.encode t ↔ s.val ≤ t.val := by
  constructor
  · rintro (eq|p)
    · exact (A.code.injective (congrArg LevelTree.Node.val eq)).le
    · exact (S.rel p).2
  · intro l
    rcases l.1.eq_or_lt with e|h
    · exact Or.inl (congrArg S.encode (Subtype.ext (same ⟨_,le_rfl,l⟩ e.symm)))
    · exact Or.inr ⟨_,t.property,_,s.property,rfl,rfl,h,l⟩

theorem normal : S.tree.Normal := by
  intro x j l
  obtain ⟨s,rfl⟩ := S.onto x
  obtain ⟨t,m,e,d⟩ := S.above s.property l.le
  exact ⟨S.encode ⟨t,m⟩,S.le_iff.mpr d,e⟩

theorem splitting : S.tree.Splitting := by
  intro x
  obtain ⟨s,rfl⟩ := S.onto x
  let _ := A.high.no_max
  obtain ⟨h,m,least⟩ := wellFounded_lt.has_min (Ioi s.val.ht) (nonempty_Ioi)
  obtain ⟨t,ht,v,hv,l,k,ne,e,d⟩ := S.split s.property m
  refine ⟨S.encode ⟨t,ht⟩,S.encode ⟨v,hv⟩,S.le_iff.mpr l,S.le_iff.mpr k,
    fun eq => ne (A.code.injective (congrArg LevelTree.Node.val eq)),?_,e.trans d.symm,?_⟩
  · exact lt_of_lt_of_eq m e.symm
  · exact fun i hi => e.le.trans (le_of_not_gt (least _ hi))

theorem closed : LevelTree.NodeClosed θ S.tree := by
  intro K f small dir
  choose v hv using fun i => S.onto (f i)
  let x := fun i => (v i).val
  obtain ⟨b,bound⟩ := A.high.strict_bound (small.trans A.lt) (fun i => (x i).ht)
  obtain ⟨a,h,eq⟩ := S.initial b
  have sub : range x ⊆ a.body := by
    rintro _ ⟨i,rfl⟩
    exact (eq _ (bound i).le).mp (v i).property
  have ch : Chain (range x) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ le
    obtain ⟨k,u,w⟩ := dir i j
    have l : x k ≤ x i := S.le_iff.mp ((hv k).le.trans (u.trans (hv i).ge))
    have d : x k ≤ x j := S.le_iff.mp ((hv k).le.trans (w.trans (hv j).ge))
    exact l.2.compare d.2 le
  obtain ⟨z,hz,fit⟩ := a.closed _ (mk_range_le.trans_lt small) ch fun _ m => sub m
  refine ⟨S.encode ⟨cut z b,(eq _ le_rfl).mpr (Approx.project hz h)⟩,fun i => ?_⟩
  rw [← hv i]
  exact S.le_iff.mpr ((fit _ (mem_range_self i)).above (bound i).le)

/-- Transport the full-product chain condition through the ordinal numbering. -/
theorem independent (F : I → Realization A)
    (cc : ∀ u : Set I, #u < θ → ChainCondition ρ (∀ i : u, ↥(F i.val).nodes)) :
    LevelTree.Independent θ (fun i => (F i).tree) := by
  intro u size f
  choose x hx using fun j (i : u) => (F i.val).onto (f j i)
  obtain ⟨j,k,ne,z,l,r⟩ := cc u size x
  exact ⟨j,k,ne,fun i => (F i.val).encode (z i),
    fun i => ((F i.val).le_iff.mpr (l i)).trans (hx j i).le,
    fun i => ((F i.val).le_iff.mpr (r i)).trans (hx k i).le⟩

end Continuum.Sealing.Realization
end
