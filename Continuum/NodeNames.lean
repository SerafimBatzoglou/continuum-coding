module

public import Continuum.NumberedNames

/-! # The original node order at a successor

A condition at the last coordinate gives an arbitrary prefix name for a
node, possibly on a finite level. There is a common dense presentation
with the order using names for numbered points.
-/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Set Value BooleanTest

namespace NumberedName

variable {P : Type} [Preorder P] {p : P} {x y : Label} {a b : Point} (T : NumberedName P)

theorem reflect (u : (T.node a x).atCond p) (v : (T.node b y).atCond p)
    (h : (T.rel a b).atCond p) : T.Below p x y := by
  by_cases e : x = y
  · exact Or.inl e
  right
  apply Value.regular
  intro q l
  obtain ⟨r,k,m,n,i,j,d⟩ := h q l
  obtain rfl := T.same (Value.down _ (k.trans l) u) i
  obtain rfl := T.same (Value.down _ (k.trans l) v) j
  exact ⟨r,k,d.resolve_left e⟩

end NumberedName

namespace Nodes
variable {P I : Type} [Preorder P] [LinearOrder I]

abbrev Pairs (P I : Type) [Preorder P] := I → Bool → NumberedName P

def numbered (N : Pairs P I) : Trees P I := fun i v => (N i v).numbered

variable {N : Pairs P I} (D : Plan (numbered N)) (i : I)

abbrev Start := D.Prefix (Iio i)

structure Step where
  prev : Start D i
  entry : Label → Value (Start D i)
  total : (⨆ x, entry x).atCond prev
  unique : ∀ r ≤ prev, ∀ x y, (entry x).atCond r → (entry y).atCond r → x = y
  valid : ∀ r ≤ prev, ∀ v x, (lit (D.sideBefore i) v).atCond r → (entry x).atCond r →
    (⨆ j, (N i v).Z 2 x j).atCond r.val.base

structure Common where
  prev : Start D i
  side : Bool
  point : Point
  label : Label
  which : (lit (D.sideBefore i) side).atCond prev
  value : ((N i side).node point label).atCond prev.val.base

variable {D i}

instance : Preorder (Step D i) where
  le a b := a.prev ≤ b.prev ∧ ∀ r ≤ a.prev, ∀ v x y, (lit (D.sideBefore i) v).atCond r →
    (a.entry x).atCond r → (b.entry y).atCond r → (N i v).Below r.val.base x y
  le_refl a := ⟨le_rfl,fun r l v x y _ u w => Or.inl (a.unique r l x y u w)⟩
  le_trans a b c h k := by
    refine ⟨h.1.trans k.1,?_⟩
    intro r l v x z side u w
    by_cases e : x = z
    · exact Or.inl e
    right
    change (pull (D.baseMap _) ((N i v).Z 1 z x)).atCond r
    apply Value.regular
    intro q d
    obtain ⟨s,m,y,j⟩ := (some_at ..).mp b.total q (d.trans (l.trans h.1))
    have sr := m.trans d
    have one := h.2 s (sr.trans l) v x y (Value.down _ sr side) (Value.down _ sr u) j
    have two := k.2 s (sr.trans (l.trans h.1)) v y z (Value.down _ sr side) j (Value.down _ sr w)
    refine ⟨s,m,?_⟩
    rcases one with rfl|xy
    · exact two.resolve_left e
    rcases two with rfl|yz
    · exact xy
    exact ((N i v).proper _).trans _ le_rfl _ _ _ yz xy

namespace Common

def labelStep (a : Common D i) : Step D i where
  prev := a.prev
  entry x := Value.const _ (x = a.label)
  total := (some_at ..).mpr fun r _ => ⟨r,le_rfl,_,rfl⟩
  unique _ _ _ _ u w := (show _ = a.label from u).trans (Eq.symm w)
  valid := by
    intro r l v x b h
    change x = a.label at h
    rw [h,lit_unique b (Value.down _ l a.which)]
    have m := (N i a.side).valid _ _ _ _ a.value
    exact (some_at ..).mpr fun s d => ⟨s,le_rfl,_,Value.down _ (d.trans l.1) m⟩

def pointStep (a : Common D i) : D.TwoStep i where
  prev := a.prev
  used := True
  entry x := Value.const _ (x = a.point)
  total _ := (some_at ..).mpr fun r _ => ⟨r,le_rfl,_,rfl⟩
  unique _ _ _ _ _ u w := (show _ = a.point from u).trans (Eq.symm w)

theorem le_iff (a b : Common D i) : a.labelStep ≤ b.labelStep ↔ a.pointStep ≤ b.pointStep := by
  constructor
  · intro h
    have l : a.prev ≤ b.prev := h.1
    have e := lit_unique a.which (Value.down _ l b.which)
    have d := h.2 _ le_rfl _ a.label b.label a.which rfl rfl
    have v := b.value
    rw [← e] at v
    have w := (N i a.side).known a.value (Value.down _ l.1 v) d
    refine ⟨l,fun _ => ⟨trivial,?_⟩⟩
    intro r k u x y side hx hy
    change x = a.point at hx
    change y = b.point at hy
    rw [hx,hy,lit_unique side (Value.down _ k a.which)]
    exact Value.down (D.compareAt ..) k w
  · intro h
    have l : a.prev ≤ b.prev := h.1
    have e := lit_unique a.which (Value.down _ l b.which)
    have d := (h.2 trivial).2 _ le_rfl _ a.point b.point a.which rfl rfl
    have v := b.value
    rw [← e] at v
    have w := (N i a.side).reflect a.value (Value.down _ l.1 v) d
    refine ⟨l,?_⟩
    intro r k u x y side hx hy
    change x = a.label at hx
    change y = b.label at hy
    rw [hx,hy,lit_unique side (Value.down _ k a.which)]
    exact (N i _).lower w k.1


theorem choose_side (r : Start D i) : ∃ q ≤ r, ∃ v, (lit (D.sideBefore i) v).atCond q := by
  obtain ⟨q,l,a|b⟩ := (D.sideBefore i).casesAt r
  · exact ⟨q,l,true,a⟩
  · exact ⟨q,l,false,b⟩

theorem label_dense (s : Step D i) : ∃ a : Common D i, a.labelStep ≤ s := by
  obtain ⟨r,l,v,b⟩ := choose_side s.prev
  obtain ⟨q,k,x,m⟩ := (some_at ..).mp s.total r l
  have level := s.valid q (k.trans l) v x (Value.down _ k b) m
  obtain ⟨u,f,j,w⟩ := (some_at ..).mp level _ le_rfl
  obtain ⟨t,g,a,y,d,e⟩ := (N i v).cofinal w
  obtain ⟨z,c,h⟩ := (D.baseMap (Iio i)).lift q t (g.trans f)
  let A : Common D i := ⟨z,v,a,y,Value.down _ (c.trans k) b,Value.down _ h d⟩
  refine ⟨A,c.trans (k.trans l),?_⟩
  intro o p v' u' y' hv hu hy
  have eq : v' = v := lit_unique hv (Value.down _ p A.which)
  have eq' := s.unique o (p.trans (c.trans (k.trans l))) y' x hy (Value.down _ (p.trans c) m)
  change u' = y at hu
  rw [eq,hu,eq']
  exact (N i v).lower e (p.1.trans h)

theorem point_dense (s : D.TwoStep i) : ∃ a : Common D i, a.pointStep ≤ s := by
  obtain ⟨r,l,v,b⟩ := choose_side s.prev
  have ex : ∃ q ≤ r, ∃ a, s.used → (s.entry a).atCond q := by
    by_cases m : s.used
    · obtain ⟨q,k,a,h⟩ := (some_at ..).mp (s.total m) r l
      exact ⟨q,k,a,fun _ => h⟩
    · exact ⟨r,le_rfl,(firstLevel,0),fun h => (m h).elim⟩
  obtain ⟨q,k,a,m⟩ := ex
  obtain ⟨t,g,y,d⟩ := (N i v).decide a q.val.base
  obtain ⟨z,c,h⟩ := (D.baseMap (Iio i)).lift q t g
  let A : Common D i := ⟨z,v,a,y,Value.down _ (c.trans k) b,Value.down _ h d⟩
  refine ⟨A,c.trans (k.trans l),fun used => ⟨trivial,?_⟩⟩
  intro o p w x x' _ hx hx'
  have eq := s.unique used o (p.trans (c.trans (k.trans l))) x' a hx'
    (Value.down _ (p.trans c) (m used))
  change x = a at hx
  rw [eq,hx]
  exact (N i w).numbered.refl _ _

end Common

variable (D i)

def labels : DenseProjection (D.TwoStep i) (Step D i) where
  graph s t := ∃ a : Common D i, s = a.pointStep ∧ t = a.labelStep
  total s := by
    obtain ⟨a,l⟩ := Common.point_dense s
    exact ⟨_,l,_,a,rfl,rfl⟩
  mono := by
    rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩ l
    exact (a.le_iff b).mpr l
  lift := by
    rintro _ _ ⟨a,rfl,rfl⟩ t l
    obtain ⟨b,k⟩ := Common.label_dense t
    exact ⟨_,(b.le_iff a).mp (k.trans l),_,k,b,rfl,rfl⟩

def numbers : DenseProjection (Step D i) (D.TwoStep i) where
  graph t s := (labels D i).graph s t
  total t := by
    obtain ⟨a,l⟩ := Common.label_dense t
    exact ⟨_,l,_,a,rfl,rfl⟩
  mono := by
    rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩ l
    exact (a.le_iff b).mp l
  lift := by
    rintro _ _ ⟨a,rfl,rfl⟩ s l
    obtain ⟨b,k⟩ := Common.point_dense s
    exact ⟨_,(b.le_iff a).mpr (k.trans l),_,k,b,rfl,rfl⟩

theorem read_labels (x : Value (Step D i)) :
    (numbers D i).read ((labels D i).read x) = x := by
  apply (numbers D i).determine
  intro t s g
  exact ((numbers D i).test g _).trans ((labels D i).test g _)

theorem read_numbers (x : Value (D.TwoStep i)) :
    (labels D i).read ((numbers D i).read x) = x := by
  apply (labels D i).determine
  intro s t g
  exact ((labels D i).test g _).trans ((numbers D i).test g _)

end Nodes
end Continuum.Iteration
end
