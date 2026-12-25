module

public import Continuum.PresentationBits
public import Continuum.IterationPrefix
public import Continuum.ChainPreservation

/-! # The two-step order at an arbitrary successor of a tree iteration

A condition may specify a name for a node. The node and the side need
not be decided by the prefix. The order tests extension in the tree
chosen by the prefix name, wherever the two nodes are decided.
-/

@[expose] public section
noncomputable section
namespace Continuum.Iteration.Plan
open Set SmallName Value BooleanTest

variable {P I : Type} [Preorder P] [LinearOrder I] {T : Trees P I}
  (D : Plan T) (i : I)

def term (t : D.terms i) : D.Prefix (Iio i) :=
  ⟨t.val,(D.legal _ _ t.property).change (fun _ h =>
    (prior_eq _ (D.earlier _ _ t.property h)).symm),D.earlier _ _ t.property⟩

def sideBefore : Value (D.Prefix (Iio i)) := ⨆ t, cone (D.term i t)

theorem side_pull : pull (D.restrictTo (IsLowerSet.Iio i)) (D.sideBefore i) = D.sideValue i := by
  rw [sideBefore,pull_join,sideValue]
  exact iSup_congr fun t => D.prefix_cone _ _

def baseMap (A : Set I) : Projection (D.Prefix A) P where
  proj p := p.val.base
  mono _ _ h := h.1
  lift p q l := by
    have h := Raw.strengthen l
    exact ⟨⟨_,p.property.1.shrink h Subset.rfl,p.property.2⟩,h,le_rfl⟩

def compareAt (v : Bool) (x y : Point) : Value (D.Prefix (Iio i)) :=
  pull (D.baseMap _) ((T i v).rel x y)

structure TwoStep where
  prev : D.Prefix (Iio i)
  used : Prop
  entry : Point → Value (D.Prefix (Iio i))
  total : used → (⨆ x, entry x).atCond prev
  unique : used → ∀ q ≤ prev, ∀ x y, (entry x).atCond q → (entry y).atCond q → x = y

namespace TwoStep
variable {D i}

instance : Preorder (D.TwoStep i) where
  le a b := a.prev ≤ b.prev ∧ (b.used → a.used ∧
    ∀ r ≤ a.prev, ∀ v x y, (lit (D.sideBefore i) v).atCond r →
      (a.entry x).atCond r → (b.entry y).atCond r → (D.compareAt i v x y).atCond r)
  le_refl a := by
    refine ⟨le_rfl,fun m => ⟨m,?_⟩⟩
    intro r l v x y _ u w
    rw [a.unique m r l x y u w]
    exact (T i v).refl _ _
  le_trans a b c h k := by
    refine ⟨h.1.trans k.1,fun m => ⟨(h.2 (k.2 m).1).1,?_⟩⟩
    intro r l v x z s u w
    apply Value.regular
    intro q d
    obtain ⟨t,le,y,f⟩ := (some_at ..).mp (b.total (k.2 m).1) q (d.trans (l.trans h.1))
    have tr := le.trans d
    have side := Value.down _ tr s
    have ax := (h.2 (k.2 m).1).2 t (tr.trans l) v x y side (Value.down _ tr u) f
    have bz := (k.2 m).2 t (tr.trans (l.trans h.1)) v y z side f (Value.down _ tr w)
    exact ⟨t,le,(T i v).trans ax bz⟩

end TwoStep

variable {D i}

def before (a : D.Prefix (Iic i)) : D.Prefix (Iio i) :=
  (D.restrictTo (IsLowerSet.Iio i)).proj (D.includeStage _ a)

theorem known {a : D.Prefix (Iic i)} (m : i ∈ a.val.supp) :
    (lit (D.sideBefore i) (a.val.side i)).atCond (before a) := by
  have rule := (D.includeStage _ a).property i m
  cases v : a.val.side i with
  | true =>
    change (pull _ (D.sideBefore i)).atCond (D.includeStage _ a)
    rw [side_pull]
    exact (D.supports m).mpr v
  | false =>
    intro r l hit
    change Decides _ _ _ (a.val.side i) at rule
    rw [v] at rule
    obtain ⟨q,k,t,c⟩ := (some_at ..).mp hit r le_rfl
    obtain ⟨s,b,d⟩ := c q le_rfl
    exact rule _ t.property ⟨s.val,b.trans (k.trans l),d⟩

def asName (a : D.Prefix (Iic i)) : D.TwoStep i where
  prev := before a
  used := i ∈ a.val.supp
  entry x := Value.const _ (x = a.val.node i)
  total _ := (some_at ..).mpr (fun q _ => ⟨q,le_rfl,_,rfl⟩)
  unique _ _ _ _ _ h k := (show _ = a.val.node i from h).trans (Eq.symm k)

theorem name_le_iff {a b : D.Prefix (Iic i)} : asName a ≤ asName b ↔ a ≤ b := by
  constructor
  · intro h
    have l : a.val.restrict (Iio i) ≤ b.val.restrict (Iio i) := h.1
    have sub : b.val.supp ⊆ a.val.supp := by
      intro j m
      rcases (show j ≤ i from b.property.2 m).eq_or_lt with rfl|lt
      · exact (h.2 m).1
      · exact (l.2.1 ⟨m,lt⟩).1
    refine ⟨l.1,sub,?_⟩
    intro j m
    rcases (show j ≤ i from b.property.2 m).eq_or_lt with rfl|lt
    · have side := known (a := b) m
      have e := lit_unique (known (a := a) (sub m)) (Value.down _ h.1 side)
      exact ⟨e,(h.2 m).2 _ le_rfl _ _ _ (Value.down _ h.1 side) rfl rfl⟩
    · exact l.2.2 j ⟨m,lt⟩
  · intro h
    have l : before a ≤ before b := Raw.restrict_mono h _
    refine ⟨l,fun m => ⟨h.2.1 m,?_⟩⟩
    intro r k v x y side hx hy
    have e := lit_unique side (Value.down _ (k.trans l) (known (a := b) m))
    change x = a.val.node i at hx
    change y = b.val.node i at hy
    rw [e,hx,hy]
    exact Value.down (D.compareAt _ _ _ _) k (h.2.2 i m).2


def pack {A : Set I} (p : D.Cond) (h : p.val.supp ⊆ A) : D.Prefix A :=
  ⟨p.val,p.property.change (fun _ m => (prior_eq _ (h m)).symm),h⟩

theorem name_dense (a : D.TwoStep i) : ∃ b : D.Prefix (Iic i), asName b ≤ a := by
  by_cases m : a.used
  · obtain ⟨r,l,x,v⟩ := (some_at ..).mp (a.total m) _ le_rfl
    have fresh : i ∉ r.val.supp := fun h => lt_irrefl i (r.property.2 h)
    obtain ⟨s,k,t,e,h⟩ := D.insert_node (D.includeStage _ r) i fresh x
    have sub : s.val.supp ⊆ Iic i := by
      intro j hj
      exact le_of_not_gt fun lt => lt_asymm lt (r.property.2 (h j lt hj))
    have u : before (pack s sub) ≤ r := Raw.restrict_le k r.property.2
    refine ⟨pack s sub,u.trans l,fun _ => ⟨t,?_⟩⟩
    intro q d w y z _ hy hz
    change y = s.val.node i at hy
    have eq := a.unique m q (d.trans (u.trans l)) x z (Value.down _ (d.trans u) v) hz
    rw [hy,e,eq]
    exact (T i w).refl _ _
  · exact ⟨pack (D.includeStage _ a.prev) (a.prev.property.2.trans Iio_subset_Iic_self),
      Raw.restrict_le le_rfl a.prev.property.2,fun h => (m h).elim⟩

variable (D i)

def toDecided : DenseProjection (D.TwoStep i) (D.Prefix (Iic i)) where
  graph a b := asName b = a
  total a := by
    obtain ⟨b,l⟩ := name_dense a
    exact ⟨_,l,b,rfl⟩
  mono := by rintro _ _ _ _ rfl rfl l; exact name_le_iff.mp l
  lift := by rintro _ _ rfl t l; exact ⟨_,name_le_iff.mpr l,t,le_rfl,rfl⟩

def fromDecided : DenseProjection (D.Prefix (Iic i)) (D.TwoStep i) where
  graph b a := asName b = a
  total b := ⟨b,le_rfl,_,rfl⟩
  mono := by rintro _ _ _ _ rfl rfl l; exact name_le_iff.mpr l
  lift := by
    rintro _ _ rfl t l
    obtain ⟨s,k⟩ := name_dense t
    exact ⟨s,name_le_iff.mp (k.trans l),_,k,rfl⟩

theorem read_decided (b : Value (D.Prefix (Iic i))) :
    (D.fromDecided i).read ((D.toDecided i).read b) = b := by
  apply Value.ext
  intro p
  exact ((D.fromDecided i).test (s := asName p) rfl _).trans
    ((D.toDecided i).test (s := p) rfl b)

theorem read_step (b : Value (D.TwoStep i)) :
    (D.toDecided i).read ((D.fromDecided i).read b) = b := by
  apply (D.toDecided i).determine
  rintro _ p rfl
  exact ((D.toDecided i).test (s := p) rfl _).trans
    ((D.fromDecided i).test (s := asName p) rfl b)

theorem step_chain_iff (ρ) :
    ChainCondition ρ (D.TwoStep i) ↔ ChainCondition ρ (D.Prefix (Iic i)) := by
  constructor
  · intro h f
    obtain ⟨a,b,n,s,k,l⟩ := h (asName ∘ f)
    obtain ⟨q,u⟩ := name_dense s
    exact ⟨a,b,n,q,name_le_iff.mp (u.trans k),name_le_iff.mp (u.trans l)⟩
  · intro h f
    choose g e using fun j => name_dense (f j)
    obtain ⟨a,b,n,s,k,l⟩ := h g
    exact ⟨a,b,n,asName s,(name_le_iff.mpr k).trans (e a),(name_le_iff.mpr l).trans (e b)⟩



/-- At a directed union of cuts, every condition is already a condition
of an earlier stage, with exactly the same finite support and base. -/
theorem limit_stage {J : Type} [Nonempty J] (A : J → Set I)
    (dir : Directed (· ⊆ ·) A) (p : D.Prefix (⋃ j, A j)) :
    ∃ j, ∃ q : D.Prefix (A j), (D.includeStage _ q) = D.includeStage _ p := by
  have bound (s : Set I) (f : s.Finite) (sub : s ⊆ ⋃ j, A j) : ∃ j, s ⊆ A j := by
    induction s, f using Set.Finite.induction_on with
    | empty => exact ⟨Classical.arbitrary J,empty_subset _⟩
    | @insert i s _ _ ih =>
      obtain ⟨j,u⟩ := mem_iUnion.mp (sub (mem_insert i s))
      obtain ⟨k,v⟩ := ih ((subset_insert i s).trans sub)
      obtain ⟨r,a,b⟩ := dir j k
      exact ⟨r,insert_subset (a u) (v.trans b)⟩
  obtain ⟨j,h⟩ := bound _ p.val.fin p.property.2
  exact ⟨j,pack (D.includeStage _ p) h,rfl⟩

theorem prefix_injective {A : Set I} (init : IsLowerSet A) :
    Function.Injective (pull (D.restrictTo init)) := by
  intro x y eq
  apply Value.ext
  intro p
  let q := D.includeStage _ p
  have u : (D.restrictTo init).proj q ≤ p := Raw.restrict_le le_rfl p.property.2
  have v : p ≤ (D.restrictTo init).proj q := p.val.below_restrict _
  constructor
  · intro m
    apply y.down v
    change (pull (D.restrictTo init) y).atCond q
    rw [← eq]
    exact x.down u m
  · intro m
    apply x.down v
    change (pull (D.restrictTo init) x).atCond q
    rw [eq]
    exact y.down u m

/-- At every successor the choice is precisely the specified name
on the preceding iteration, including names depending on all its stages. -/
theorem realize_sides [WellFoundedLT I]
    (next : ∀ i : I, ∀ S : Rules T, Value (Stage S (Iio i))) :
    ∃ D : Plan T, ∀ i, D.sideBefore i = next i (prior D.terms (Iio i)) := by
  obtain ⟨D,h⟩ := choose_names T Iio (fun _ => Subset.rfl) IsLowerSet.Iio next
  exact ⟨D,fun i => D.prefix_injective (IsLowerSet.Iio i) ((D.side_pull i).trans (h i))⟩


end Continuum.Iteration.Plan
end
