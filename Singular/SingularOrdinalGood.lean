import SingularOrdinalLists
import Continuum.OrdinalParameters
import Continuum.Comparison
import Continuum.PowerRows
/-! The Boolean good-order criterion with ordinal levels. Definitions
of finite levels and the syntax for the original construction stay in
Paper I. Here we use its general matrix and prefix constructors. -/
open Continuum.FiniteHeight.Template.Boolean (inj inj_subst list_bound inj_witness read_vec give_vec truth_sub)
open Continuum.FiniteHeight.Template
/- Adapted from FreshValues, IdealValues and CertifiedRows. -/
/-! # A certified graph for the new subsets on every cone -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

open Language.Matrix (add)
open Iteration.Final


variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}


abbrev Entry (m : Ordinal.{0}) (P : Type) [Preorder P] [Nonempty P] := Candidates (aleph m) P

def atOrd (P : Type) [Preorder P] [Nonempty P] (m : Ordinal.{0}) (j : Positions m) : Entry m P :=
  ⟨below P (aleph (m+1)).ord j, Packed.ground_packed (aleph0_le_aleph _) _
    (Ordinal.card_le_iff.mpr (by rw [succ_aleph]; exact j.toOrd.property))⟩

def topSet (P : Type) [Preorder P] [Nonempty P] (m : Ordinal.{0}) := ground P (aleph m).ord


def objects {J : Type} (x : J → Entry m P) (j : J) := (x j).val

def powerDomain (m : Ordinal.{0}) (x : Obj P) := x ⊆ᴮ topSet P m

def query (m : Ordinal.{0}) (x : Obj P) (φ : Existential Bool) (D : Obj P → Value P) :=
  existsIn (Ideal.inputs (topSet P m) x) φ D

theorem query_subst {φ : Existential Bool} (e : (x =ᴮ y).atCond p)
    (h : (query m x φ D).atCond p) : (query m y φ D).atCond p := by
  rw [query,existsIn,some_at] at h ⊢
  intro q l
  obtain ⟨r,k,t,a,g⟩ := h q l
  refine ⟨r,k,t,a,truth_subst _ g ?_⟩
  rintro (_|(_|_))
  · exact eq_refl _ _
  · exact eq_refl _ _
  · exact Value.down _ (k.trans l) e

def checksRow (m : Ordinal.{0}) (φ : Existential FiniteHeight.Entry) (b x bag : Obj P) :=
  truth φ.check (add (entry (topSet P m) b x) bag)

/-- Soundness allows an arbitrary certificate from V. Completeness
gives small names for both the enumerated object and its certificate. -/
structure Certified (p : P) (G : Positions m → Obj P → Value P)
    (φ : Existential FiniteHeight.Entry) : Prop where
  sound : ∀ i x bag q, q ≤ p → (checksRow m φ (atOrd P m i).val x bag).atCond q →
    (G i x).atCond q
  give : ∀ i x q, q ≤ p → (G i x).atCond q → dense q fun r =>
    ∃ y w : Entry m P, (x =ᴮ y.val).atCond r ∧
      (checksRow m φ (atOrd P m i).val y.val w.val).atCond r

theorem check_congr {c : Obj P} (e : (b =ᴮ c).atCond p) (a : (x =ᴮ y).atCond p)
    (h : (checksRow m φ b x bag).atCond p) : (checksRow m φ c y bag).atCond p := by
  apply truth_subst _ h
  rintro (_|(_|_|_))
  all_goals first | exact e | exact a | exact eq_refl _ _

end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/PrefixValues.lean. -/
/-! # Interpreting the proper-prefix formula in the Boolean universe -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

open Language.Matrix (add)
open Iteration.Final


variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}


def rowIn (m : Ordinal.{0}) (φ : Existential FiniteHeight.Entry) (bag b x : Obj P) :=
  ⨆ w : Obj P, w ∈ᴮ bag ⊓ checksRow m φ b x w

def bothWays (m : Ordinal.{0}) (φ : Existential FiniteHeight.Entry) (A b bag : Obj P) :=
  (⨅ t : Obj P, t ∈ᴮ b ⟹ ⨆ x : Obj P, x ∈ᴮ A ⊓ rowIn m φ bag t x) ⊓
    ⨅ x : Obj P, x ∈ᴮ A ⟹ ⨆ t : Obj P, t ∈ᴮ b ⊓ rowIn m φ bag t x

def prefixCheck (m : Ordinal.{0}) (φ : Existential FiniteHeight.Entry) (A bag : Obj P) :=
  truth (Prefix.formula φ).check (add (Ideal.inputs (topSet P m) A) bag)

theorem prefix_row {α : Type} (v : α → Obj P) (k b x w : α) :
    truth (Prefix.atRow φ k b x w) v =
      truth φ.check (add (entry (v k) (v b) (v x)) (v w)) := by
  rw [Prefix.atRow,truth_rename]
  apply congrArg (truth φ.check)
  funext i
  rcases i with _|(_|_|_) <;> rfl

theorem prefix_value (A bag : Obj P) :
    prefixCheck m φ A bag =
      ⨆ b : Obj P, b ∈ᴮ bag ⊓ ⨆ f : Obj P, f ∈ᴮ bag ⊓
        (ordinalValue b ⊓ (inj b (topSet P m) f ⊓ bothWays m φ A b bag)) := by
  simp only [prefixCheck,Prefix.formula,Prefix.both,prefix_row,truth_exists,
    truth_ordinal,truth_inj,truth,Matrix.add_none,Matrix.add_some,inj,bothWays,
    rowIn,checksRow]
  rfl

theorem prefix_index (lev : FiniteLevels P) {f : Obj P} (ord : (ordinalValue b).atCond p)
    (sz : (inj b (topSet P m) f).atCond p) : ∃ i : Positions m, ∃ q ≤ p,
      (b =ᴮ (atOrd P m i).val).atCond q := by
  obtain ⟨q,l,c,e⟩ := Iteration.Prescribe.decide_ordinal b p ((Internal.ordinal_iff ..).mp ord)
  have small := list_bound lev (aleph0_le_aleph m) (card_ord (aleph m)).le
    (inj_subst e (eq_refl _ _) (Value.down _ l sz))
  have lt : c < (aleph (m+1)).ord := by
    rw [← succ_aleph]
    exact Ordinal.card_le_iff.mp small
  refine ⟨Ordinal.ToType.mk ⟨c,lt⟩,q,l,?_⟩
  simpa only [atOrd,below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using e

theorem in_prefix (h : (b ∈ᴮ (atOrd P m i).val).atCond p) :
    dense p fun q => ∃ j < i, (b =ᴮ (atOrd P m j).val).atCond q := by
  intro q l
  obtain ⟨r,d,c,w,e⟩ := (mem_ground ..).mp h q l
  let j : Positions m := Ordinal.ToType.mk ⟨c,w.trans i.toOrd.property⟩
  have u : (b =ᴮ (atOrd P m j).val).atCond r := by
    simpa only [j,atOrd,below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using e
  have g := mem_subst u (eq_refl _ _) (Value.down _ (d.trans l) h)
  change (below P _ j ∈ᴮ below P _ i).atCond r at g
  rw [Compiled.slot_mem] at g
  exact ⟨r,d,j,g,u⟩

theorem prefix_mem (h : j < i) (p : P) :
    ((atOrd P m j).val ∈ᴮ (atOrd P m i).val).atCond p := by
  change (below P _ j ∈ᴮ below P _ i).atCond p
  rw [Compiled.slot_mem]
  exact h

end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/ReadPrefix.lean. -/
/-! # Reading an arbitrary bag that claims to certify a proper prefix -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

open Language.Matrix (add)
open Iteration.Final


variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}

def RangeAt (G : Positions m → Obj P → Value P) (A : Obj P) (i : Positions m) (q : P) :=
  ∀ x, Same q (x ∈ᴮ A) (ListAt.initial G i x)

theorem RangeAt.down (a : RangeAt G A i q) (l : r ≤ q) : RangeAt G A i r :=
  fun x _ k => a x _ (k.trans l)

theorem RangeAt.eq {B : Obj P} (a : RangeAt G A i q) (b : RangeAt G B i q) :
    (A =ᴮ B).atCond q := by
  apply (Internal.eq_iff ..).mpr
  exact fun x r l => (a x r l).trans (b x r l).symm

theorem Certified.rowIn_sound (c : Certified p G φ) (l : q ≤ p)
    (e : (b =ᴮ (atOrd P m i).val).atCond q)
    (h : (rowIn m φ bag b x).atCond q) : (G i x).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,w,_,t⟩ := (some_at ..).mp h r d
  have u := k.trans d
  exact ⟨s,k,c.sound _ _ w s (u.trans l) (check_congr (Value.down _ u e) (eq_refl _ _) t)⟩

theorem ListAt.range_of_both (a : ListAt p D G) (c : Certified p G φ) (l : q ≤ p)
    (e : (b =ᴮ (atOrd P m i).val).atCond q)
    (h : (bothWays m φ A b bag).atCond q) : RangeAt G A i q := by
  intro x r d
  constructor
  · intro hit
    apply initial_at.mpr
    intro s k
    have v := (imp_at ..).mp ((all_at ..).mp h.2 x) r d hit
    obtain ⟨t,o,j,u,w⟩ := (some_at ..).mp v s k
    have tq := o.trans (k.trans d)
    obtain ⟨b',r',j',lt,g⟩ := in_prefix (mem_subst (eq_refl _ _) (Value.down _ tq e) u) t le_rfl
    exact ⟨b',r'.trans o,j',lt,c.rowIn_sound (r'.trans (tq.trans l)) g (Value.down _ r' w)⟩
  · intro hit
    apply Value.regular
    intro s k
    obtain ⟨t,o,j,lt,g⟩ := initial_at.mp hit s k
    let J := (atOrd P m j).val
    have tq := o.trans (k.trans d)
    have jb := mem_subst (eq_refl J t) (eq_flip (Value.down _ tq e)) (prefix_mem lt t)
    have v := (imp_at ..).mp ((all_at ..).mp h.1 J) t tq jb
    obtain ⟨u,f,y,b,w⟩ := (some_at ..).mp v t le_rfl
    have up := f.trans (tq.trans l)
    have eq := a.single j _ _ u up (Value.down _ f g) (c.rowIn_sound up (eq_refl _ _) w)
    exact ⟨u,f.trans o,mem_subst (eq_flip eq) (eq_refl _ _) b⟩

theorem ListAt.prefix_sound (a : ListAt p D G) (c : Certified p G φ) (lev : FiniteLevels P)
    (l : q ≤ p) (h : (prefixCheck m φ A bag).atCond q) :
    dense q fun r => ∃ i, RangeAt G A i r := by
  rw [prefix_value] at h
  intro r d
  obtain ⟨s,k,b,_,t⟩ := (some_at ..).mp h r d
  obtain ⟨v,u,_,_,ord,sz,both⟩ := (some_at ..).mp t s le_rfl
  obtain ⟨i,w,z,e⟩ := prefix_index lev ord sz
  have wr := z.trans (u.trans k)
  exact ⟨w,wr,i,a.range_of_both c (wr.trans (d.trans l)) e (Value.down _ z both)⟩

end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/PackPrefix.lean. -/
/-! # A small certificate for the exact range of a short prefix -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

open Language.Matrix (add)
open Iteration.Final


variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}

open BooleanTest.Game (insert_packed)

theorem pack_prefix {T : Type} (size : #T ≤ aleph m)
    (j : T → Set.Iio i) (u : T → P) (y w : T → Entry m P)
    (ok : ∀ t, (checksRow m φ (atOrd P m (j t).val).val (y t).val (w t).val).atCond (u t))
    (pred : ∀ k : Set.Iio i, ∀ r ≤ q, ∃ t, j t = k ∧ Compatible r (u t)) :
    ∃ A bag : Entry m P, (prefixCheck m φ A.val bag.val).atCond q ∧
      (bothWays m φ A.val (atOrd P m i).val bag.val).atCond q := by
  let B := atOrd P m i
  have inf := aleph0_le_aleph (m : Ordinal.{0})
  have sm : i.toOrd.val.card ≤ aleph m :=
    Ordinal.card_le_iff.mpr (by rw [succ_aleph]; exact i.toOrd.property)
  obtain ⟨f,sz,hf⟩ := inj_witness inf sm q
  let A : Obj P := .mk T (objects y) (fun t => cone (u t))
  have sa : Packed (aleph m) A := Packed.of_members inf size (fun t => (y t).property)
  let bag := insert B.val (insert f (family (objects w)))
  have sb : Packed (aleph m) bag := insert_packed inf B.property (insert_packed inf sz
    (Packed.of_family inf _ size (fun t => (w t).property)))
  have use (t : T) (s : P) (l : s ≤ u t) :
      ((w t).val ∈ᴮ bag ⊓ checksRow m φ (atOrd P m (j t).val).val (y t).val (w t).val).atCond s := by
    rw [bSet.mem_insert1,bSet.mem_insert1]
    exact ⟨right_at (right_at (family_entry (objects w) t s)),Value.down _ l (ok t)⟩
  suffices b : (bothWays m φ A B.val bag).atCond q by
    refine ⟨⟨A,sa⟩,⟨bag,sb⟩,?_,b⟩
    rw [prefix_value]
    refine pick_at B.val ⟨?_,pick_at f ⟨?_,(Internal.ordinal_iff ..).mpr (ground_ord _ _),hf,b⟩⟩
    · rw [bSet.mem_insert1]
      exact left_at (eq_refl _ _)
    · rw [bSet.mem_insert1,bSet.mem_insert1]
      exact right_at (left_at (eq_refl _ _))
  constructor
  · apply (all_at ..).mpr
    intro z
    apply (imp_at ..).mpr
    intro r l a
    apply (some_at ..).mpr
    intro s d
    obtain ⟨v,b,k,h,e⟩ := in_prefix (i := i) a s d
    obtain ⟨t,eq,r',g,m⟩ := pred ⟨k,h⟩ v (b.trans (d.trans l))
    have chk := (use t r' m).2
    rw [eq] at chk
    have mem : ((y t).val ∈ᴮ A).atCond r' :=
      entry_mem A t (fun _ l => ⟨_,le_rfl,l.trans m⟩)
    exact ⟨r',g.trans b,_,mem,pick_at (w t).val ⟨(use t r' m).1,
      check_congr (eq_flip (Value.down _ g e)) (eq_refl _ _) chk⟩⟩
  · apply (all_at ..).mpr
    intro x
    apply (imp_at ..).mpr
    intro r _ a
    apply (some_at ..).mpr
    intro s d
    obtain ⟨v,b,t,h,e⟩ := (raw_member ..).mp a s d
    change T at t
    obtain ⟨r',g,m⟩ := h v le_rfl
    have c := use t r' m
    exact ⟨r',g.trans b,_,prefix_mem (j t).property r',pick_at (w t).val
      ⟨c.1,check_congr (eq_refl _ _) (eq_flip (Value.down _ g e)) c.2⟩⟩



theorem ListAt.prefix_complete (a : ListAt p D G) (c : Certified p G φ)
    (cap : Collects (aleph m) P) (i : Positions m) :
    dense p fun q => ∃ A bag : Entry m P, RangeAt G A.val i q ∧
      (prefixCheck m φ A.val bag.val).atCond q := by
  intro r l
  let S (k : Set.Iio i) := {s : P | ∃ y w : Entry m P,
    (checksRow m φ (atOrd P m k.val).val y.val w.val).atCond s}
  obtain ⟨q,d,t,sub,size,pred⟩ := cap.select (aleph0_le_aleph _) (short i) S r
  let T := Σ k, ↥(t k)
  let u (z : T) := z.2.val
  choose y w ok using fun z : T => show ∃ y w : Entry m P,
    (checksRow m φ (atOrd P m z.1.val).val y.val w.val).atCond (u z) from sub z.1 z.2.property
  have many (k : Set.Iio i) (s) (b : s ≤ q) : ∃ z : T, z.1 = k ∧ Compatible s (u z) := by
    have sp := b.trans (d.trans l)
    obtain ⟨v,e,x,g⟩ := (some_at ..).mp (a.supply k.val) s sp
    obtain ⟨o,h,Y,W,_,m⟩ := c.give _ _ v (e.trans sp) g v le_rfl
    obtain ⟨j,n,f,u,v⟩ := pred k o (h.trans (e.trans b)) ⟨Y,W,m⟩
    exact ⟨⟨k,j,n⟩,rfl,f,u.trans (h.trans e),v⟩
  obtain ⟨A,bag,h,k⟩ := pack_prefix size Sigma.fst u y w ok many
  exact ⟨q,d,A,bag,a.range_of_both c (d.trans l) (eq_refl _ _) k,h⟩

end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/SegmentValues.lean. -/
/-! # All proper initial segments in V and in the hereditary universe -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

open Language.Matrix (add)
open Iteration.Final


variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}

def segment (D : Obj P → Value P) (G : Positions m → Obj P → Value P) (A : Obj P) :=
  ⨆ y : Obj P, D y ⊓ ⨅ x : Obj P,
    (x ∈ᴮ A ⟹ earlier G x y) ⊓ (earlier G x y ⟹ x ∈ᴮ A)

theorem segment_at :
    (segment D G A).atCond p ↔ dense p fun q =>
      ∃ y, (D y).atCond q ∧ ∀ x, Same q (x ∈ᴮ A) (earlier G x y) := by
  simp only [segment,some_at,inf_at,all_at,imp,imp_at,dense,Same]
  constructor
  · intro h q l
    obtain ⟨r,d,y,b,m⟩ := h q l
    exact ⟨r,d,y,b,fun x t k => ⟨(m x).1 t k,(m x).2 t k⟩⟩
  · intro h q l
    obtain ⟨r,d,y,b,m⟩ := h q l
    exact ⟨r,d,y,b,fun x => ⟨fun t k => (m x t k).mp,fun t k => (m x t k).mpr⟩⟩

variable (a : ListAt p D G)
include a

theorem ListAt.proper_ranges (cap : Collects (aleph m) P) (l : q ≤ p) :
    (segment D G A).atCond q ↔ dense q fun r => ∃ i, RangeAt G A i r := by
  rw [segment_at]
  constructor
  · intro h r d
    obtain ⟨s,k,y,b,f⟩ := h r d
    have sp := k.trans (d.trans l)
    obtain ⟨t,o,i,g⟩ := (some_at ..).mp (a.first_total sp b) s le_rfl
    exact ⟨t,o.trans k,i,fun x v u => (f x v (u.trans o)).trans
      (a.endpoint ((u.trans o).trans sp) (Value.down _ u g)).symm⟩
  · intro h r d
    obtain ⟨s,k,i,b⟩ := h r d
    have sp := k.trans (d.trans l)
    obtain ⟨t,o,y,g,j⟩ := (some_at ..).mp (a.proper cap i) s sp
    exact ⟨t,o.trans k,y,g,fun x v u => (b x v (u.trans o)).trans
      (a.cut ((u.trans o).trans sp) (Value.down _ u g) (Value.down _ u j))⟩

theorem ListAt.segments (c : Certified p G φ) (lev : FiniteLevels P)
    (cap : Collects (aleph m) P) {H : Obj P → Value P}
    (inc : ∀ x, Packed (aleph m) x → H x = ⊤) (A : Obj P) :
    Same p (query m A (Prefix.formula φ) H) (segment D G A) := by
  intro q l
  rw [a.proper_ranges cap l]
  constructor
  · intro h r d
    obtain ⟨s,k,_,_,g⟩ := (some_at ..).mp h r d
    obtain ⟨t,o,i,b⟩ := a.prefix_sound c lev (k.trans (d.trans l)) g s le_rfl
    exact ⟨t,o.trans k,i,b⟩
  · intro h
    apply Value.regular
    intro r d
    obtain ⟨s,k,i,b⟩ := h r d
    obtain ⟨t,o,B,w,e,u⟩ := a.prefix_complete c cap i s (k.trans (d.trans l))
    have eq := e.eq (b.down o)
    refine ⟨t,o.trans k,query_subst eq (pick_at w.val ⟨?_,u⟩)⟩
    rw [inc w.val w.property]
    trivial

end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/CompareSplit.lean. -/
/-! # Comparing arbitrary names by a certified separating segment -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

open Language.Matrix (add)
open Iteration.Final


variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}
variable {H : Obj P → Value P}

def comparison (m : Ordinal.{0}) (φ : Existential FiniteHeight.Entry) (H : Obj P → Value P) (x y : Obj P) :=
  existsIn (entry (topSet P m) x y) φ H

def splitBody (φ : Existential FiniteHeight.Entry) : Language.Matrix Catalog.CompSlots :=
  let cert := (Prefix.formula φ).check.rename (add (Ideal.inputs (.inl (some .k)) (.inr 0)) (.inr 1))
  cert.and ((Language.Matrix.mem (.inl (some .b)) (.inr 0)).and
    (Language.Matrix.mem (.inl (some .x)) (.inr 0)).neg)

theorem split_body (m : Ordinal.{0}) (x y bag : Obj P) (t : Fin 2 → Obj P) :
    let v := Sum.elim (add (entry (topSet P m) x y) bag) t
    truth (splitBody φ) v =
      prefixCheck m φ (t 0) (t 1) ⊓ (x ∈ᴮ t 0 ⊓ (y ∈ᴮ t 0)ᶜ) := by
  intro v
  have e : v ∘ add (Ideal.inputs (.inl (some .k)) (.inr 0)) (.inr 1) =
      add (Ideal.inputs (topSet P m) (t 0)) (t 1) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  rw [splitBody,Compiled.t_and,truth_rename,e,Compiled.t_and,Compiled.t_mem,
    Compiled.t_neg,Compiled.t_mem]
  rfl

theorem give_split (inc : ∀ x, Packed (aleph m) x → H x = ⊤) (a w : Entry m P)
    (h : (prefixCheck m φ a.val w.val).atCond p)
    (u : (x ∈ᴮ a.val).atCond p) (v : (y ∈ᴮ a.val)ᶜ.atCond p) :
    (comparison m (Catalog.splitTest φ) H x y).atCond p := by
  let t : Fin 2 → Entry m P := ![a,w]
  let b := family (objects t)
  have small : Packed (aleph m) b := Packed.of_family (aleph0_le_aleph _) _
    (mk_lt_aleph0.le.trans (aleph0_le_aleph _)) (fun j => (t j).property)
  apply pick_at b
  refine ⟨by rw [inc _ small]; trivial,?_⟩
  refine give_vec (f := splitBody φ) (objects t) id rfl ?_
  rw [split_body (φ := φ) m x y b (objects t ∘ id)]
  exact ⟨h,u,v⟩

theorem ListAt.compare_split (a : ListAt p D G) (c : Certified p G φ) (lev : FiniteLevels P)
    (cap : Collects (aleph m) P) (inc : ∀ x, Packed (aleph m) x → H x = ⊤)
    (l : q ≤ p) (dy : (D y).atCond q) :
    (comparison m (Catalog.splitTest φ) H x y).atCond q ↔ (earlier G x y).atCond q := by
  constructor
  · intro h
    apply Value.regular
    intro r d
    obtain ⟨s,k,b,_,u⟩ := (some_at ..).mp h r d
    obtain ⟨v,f,t,g⟩ := read_vec _ (splitBody φ) u s le_rfl
    rw [split_body (φ := φ) m x y b t] at g
    have vq := f.trans (k.trans d)
    obtain ⟨w,e,i,j⟩ := a.prefix_sound c lev (vq.trans l) g.1 v le_rfl
    obtain ⟨z,o,n,m⟩ := (some_at ..).mp (a.first_total l dy) w (e.trans vq)
    have big : i ≤ n := le_of_not_gt fun lt => g.2.2 z (o.trans e)
      ((j y z o).mpr ((initial_iff m).mpr lt))
    have left := (j x z o).mp (Value.down _ (o.trans e) g.2.1)
    obtain ⟨z',b',j',lt,n'⟩ := initial_at.mp left z le_rfl
    exact ⟨z',b'.trans (o.trans (e.trans (f.trans k))),pick_at n
      ⟨pick_at (⟨j',lt.trans_le big⟩ : Set.Iio n) n',Value.down _ b' m⟩⟩
  · intro h
    apply Value.regular
    intro r d
    obtain ⟨s,k,i,u,f⟩ := (some_at ..).mp h r d
    obtain ⟨v,b,A,w,e,t⟩ := a.prefix_complete c cap i s (k.trans (d.trans l))
    refine ⟨v,b.trans k,give_split inc A w t ((e x v le_rfl).mpr (Value.down _ b u)) ?_⟩
    exact fun z o m => f.2 z (o.trans b) ((e y z o).mp m)

end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/CompareGuards.lean. -/
/-! # The scope and both signs of the membership comparison -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

open Language.Matrix (add)
open Iteration.Final


variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}
variable {H : Obj P → Value P}

def allowed (m : Ordinal.{0}) (full : Bool) (x y : Obj P) :=
  if full then (⊤ : Value P) else powerDomain m x ⊓ powerDomain m y

theorem guard_value (m : Ordinal.{0}) (full : Bool) (x y : Obj P) :
    truth (Catalog.guard full) (entry (topSet P m) x y) = allowed m full x y := by
  cases full
  · rw [Catalog.guard,ite_eq_right (by decide),Compiled.t_and,truth_sub,truth_sub]
    rfl
  · rw [Catalog.guard,ite_eq_left rfl,Compiled.t_eq]
    exact top_unique fun p _ => eq_refl _ _

theorem good_sign (m : Ordinal.{0}) (full : Bool) (x y : Obj P) :
    comparison m (Catalog.positive full φ) H x y =
      allowed m full x y ⊓ comparison m (Catalog.splitTest φ) H x y := by
  unfold comparison existsIn
  rw [inf_iSup_eq]
  apply iSup_congr
  intro w
  have e : add (entry (topSet P m) x y) w ∘ some = entry (topSet P m) x y := rfl
  rw [Catalog.positive,Compiled.t_and,truth_rename,e,guard_value,inf_left_comm]

theorem bad_sign (m : Ordinal.{0}) (full : Bool) (inc : ∀ x, Packed (aleph m) x → H x = ⊤) (x y : Obj P) :
    comparison m (Catalog.negative full φ) H x y = (allowed m full x y)ᶜ ⊔
      (x =ᴮ y ⊔ comparison m (Catalog.splitTest φ) H y x) := by
  have all : (⨆ w, H w) = ⊤ := top_unique (le_iSup_of_le (topSet P m)
    (inc _ (Packed.ground_packed (aleph0_le_aleph _) _ (card_ord _).le)).ge)
  have one (w : Obj P) :
      truth (Catalog.negative full φ).check (add (entry (topSet P m) x y) w) =
        ((allowed m full x y)ᶜ ⊔ x =ᴮ y) ⊔ checksRow m (Catalog.splitTest φ) y x w := by
    have e : add (entry (topSet P m) x y) w ∘ some = entry (topSet P m) x y := rfl
    have s : add (entry (topSet P m) x y) w ∘ Option.map Catalog.swap =
        add (entry (topSet P m) y x) w := by
      funext i
      rcases i with _|(_|_|_) <;> rfl
    rw [Catalog.negative,truth_or,truth_rename,e,truth_or,Compiled.t_neg,guard_value,
      Compiled.t_eq,Existential.rename,truth_rename,s]
    rfl
  unfold comparison existsIn
  simp only [one,inf_sup_left,iSup_sup_eq,← iSup_inf_eq,all,top_inf_eq,sup_assoc]
  rfl



/-- The guards only have to be exact on the square of H. -/
def InScope (p : P) (m : Ordinal.{0}) (D : Obj P → Value P) (full : Bool) :=
  ∀ x y q, q ≤ p → (hereditary (aleph (m+1)) x).atCond q →
    (hereditary (aleph (m+1)) y).atCond q →
    ((allowed m full x y).atCond q ↔ (D x ⊓ D y).atCond q)

theorem ListAt.signs (a : ListAt p D G) (c : Certified p G φ) (lev : FiniteLevels P)
    (cap : Collects (aleph m) P) {full : Bool} (scope : InScope p m D full) (l : q ≤ p)
    (hx : (hereditary (aleph (m+1)) x).atCond q) (hy : (hereditary (aleph (m+1)) y).atCond q) :
    let H := hereditary (P := P) (aleph (m+1))
    ((comparison m (Catalog.positive full φ) H x y).atCond q ↔ (earlier G x y).atCond q) ∧
    ((comparison m (Catalog.negative full φ) H x y).atCond q ↔ (earlier G x y)ᶜ.atCond q) := by
  intro H
  have inc := admits_packed (aleph0_le_aleph _) cap (aleph_lt_aleph.mpr (show m < m+1 by rw [← Order.succ_eq_add_one]; exact Order.lt_succ _))
  rw [good_sign,bad_sign _ _ inc,inf_at,scope _ _ _ l hx hy,imp_at]
  constructor
  · exact ⟨fun h => (a.compare_split c lev cap inc l h.1.2).mp h.2,fun h =>
      ⟨a.typed l h,(a.compare_split c lev cap inc l (a.typed l h).2).mpr h⟩⟩
  constructor
  · intro h r d b
    have rp := d.trans l
    have t := a.typed rp b
    obtain ⟨s,k,e|e⟩ := h r d ((scope x y r rp (Value.down _ d hx)
      (Value.down _ d hy)).mpr t) r le_rfl
    · exact a.different rp b s k e
    have sp := k.trans rp
    have back := (a.compare_split c lev cap inc sp (Value.down _ k t.1)).mp e
    exact a.different sp (a.transitive sp (Value.down _ k b) back) s le_rfl (eq_refl _ _)
  · intro h r d u
    have rp := d.trans l
    have t := (scope x y r rp (Value.down _ d hx) (Value.down _ d hy)).mp u
    apply Value.regular
    intro s k
    obtain ⟨w,b,f|f⟩ := a.total rp t.1 t.2 s k
    · exact (h w (b.trans (k.trans d)) f).elim
    obtain ⟨z,e,v|v⟩ := f w le_rfl
    · exact ⟨z,e.trans b,left_at v⟩
    have zr := e.trans (b.trans k)
    exact ⟨z,e.trans b,right_at ((a.compare_split c lev cap inc (zr.trans rp)
      (Value.down _ zr t.1)).mpr v)⟩

end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/OrderGraphs.lean. -/
/-! # Realizing the ordering and rank map as sets of ordered pairs -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

open Language.Matrix (add)
open Iteration.Final


variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}
variable {H : Obj P → Value P}

def binary (X Y : Obj P) (f : Obj P → Obj P → Value P) : Obj P :=
  .mk (X.type × Y.type) (fun t => bSet.pair (X.func t.1) (Y.func t.2))
    (fun t => X.bval t.1 ⊓ (Y.bval t.2 ⊓ f (X.func t.1) (Y.func t.2)))

theorem binary_mem {X Y : Obj P} {f : Obj P → Obj P → Value P}
    (ext : ∀ u v x y q, q ≤ p → (u =ᴮ x).atCond q → (v =ᴮ y).atCond q →
      (f u v).atCond q → (f x y).atCond q)
    (bounds : ∀ u v q, q ≤ p → (f u v).atCond q → (u ∈ᴮ X ⊓ v ∈ᴮ Y).atCond q) :
    (bSet.pair x y ∈ᴮ binary X Y f).atCond p ↔ (f x y).atCond p := by
  rw [raw_member]
  constructor
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,d,j,⟨_,_,b⟩,e⟩ := h q l
    have eq := SmallName.pair_eq e
    exact ⟨r,d,ext _ _ _ _ _ (d.trans l) (eq_flip eq.1) (eq_flip eq.2) b⟩
  · intro h q l
    have m := bounds _ _ _ le_rfl h
    obtain ⟨r,d,i,g,e⟩ := (raw_member ..).mp m.1 q l
    obtain ⟨s,k,j,b,u⟩ := (raw_member ..).mp m.2 r (d.trans l)
    have sp := k.trans (d.trans l)
    have a := Value.down _ k e
    exact ⟨s,k.trans d,(i,j),⟨Value.down _ k g,b,ext _ _ _ _ s sp a u (Value.down _ sp h)⟩,
      pair_of_eq a u⟩

def enumerated (G : Positions m → Obj P → Value P) (b x : Obj P) :=
  ⨆ i, b =ᴮ (atOrd P m i).val ⊓ G i x

variable (a : ListAt p D G)
include a

theorem ListAt.bounded (c : Certified p G φ) (cap : Collects (aleph m) P)
    (l : q ≤ p) (h : (D x).atCond q) : (x ∈ᴮ domain (aleph m) P).atCond q := by
  apply Value.regular
  intro r d
  obtain ⟨s,k,i,g⟩ := (some_at ..).mp (a.onto _ _ l h) r d
  obtain ⟨t,b,y,_,e,_⟩ := c.give i _ s (k.trans (d.trans l)) g s le_rfl
  exact ⟨t,b.trans k,mem_subst (eq_flip e) (eq_refl _ _)
    (y.property.in_domain (aleph0_le_aleph _) cap le_rfl _)⟩

theorem ListAt.as_relation (bound : ∀ x q, q ≤ p → (D x).atCond q →
    (x ∈ᴮ domain (aleph m) P).atCond q) :
    ∃ E : Obj P, ∀ x y, Same p (bSet.pair x y ∈ᴮ E) (earlier G x y) := by
  refine ⟨binary (domain (aleph m) P) (domain (aleph m) P) (earlier G),fun x y q l =>
    binary_mem ?_ ?_⟩
  · intro u v x y r d e b h
    have t := a.earlier_subst (d.trans l) b h
    apply Value.regular
    intro s k
    obtain ⟨z,o,i,m,f⟩ := (some_at ..).mp t s k
    obtain ⟨w,j,c,lt,g⟩ := initial_at.mp m z le_rfl
    have wr := j.trans (o.trans k)
    exact ⟨w,j.trans o,pick_at i ⟨pick_at (⟨c,lt⟩ : Set.Iio i)
      (a.ext _ _ _ w (wr.trans (d.trans l)) g (Value.down _ wr e)),Value.down _ j f⟩⟩
  · intro u v r d h
    have rp := d.trans l
    have t := a.typed rp h
    exact ⟨bound u r rp t.1,bound v r rp t.2⟩

theorem ListAt.as_function (bound : ∀ x q, q ≤ p → (D x).atCond q →
    (x ∈ᴮ domain (aleph m) P).atCond q) :
    ∃ E : Obj P, ∀ b x, Same p (bSet.pair b x ∈ᴮ E) (enumerated G b x) := by
  refine ⟨binary (topSet P (m+1)) (domain (aleph m) P) (enumerated G),fun b x q l =>
    binary_mem ?_ ?_⟩
  · intro u v x y r d e b h
    apply (some_at ..).mpr
    intro s k
    obtain ⟨z,o,i,m,f⟩ := (some_at ..).mp h s k
    have zr := o.trans k
    exact ⟨z,o,i,eq_trans (eq_flip (Value.down _ zr e)) m,
      a.ext _ _ _ z (zr.trans (d.trans l)) f (Value.down _ zr b)⟩
  · intro u v r d h
    apply Value.regular
    intro s k
    obtain ⟨z,o,i,m,f⟩ := (some_at ..).mp h s k
    have zp := o.trans (k.trans (d.trans l))
    exact ⟨z,o,mem_subst (eq_flip m) (eq_refl _ _) (mem_lt i.toOrd.property z),
      bound v z zp (a.valid _ _ _ zp f)⟩

end Continuum.FiniteHeight.Transfinite
end

/- Adapted from Continuum/BooleanGood.lean. -/
/-! # The good well-order criterion in a Boolean extension -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Transfinite
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : Ordinal.{0}}
    {D : Obj P → Value P} {G : Positions m → Obj P → Value P}
    {x y z : Obj P} {i j : Positions m}

open Language.Matrix (add)
open Iteration.Final


variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}
variable {H : Obj P → Value P}

/-- All comparisons are on arbitrary names. Both the relation and the
isomorphism with the indicated initial ordinal have set representatives. -/
structure GoodAt (p : P) (D : Obj P → Value P) (G : Positions m → Obj P → Value P)
    (full : Bool) (φ : Existential FiniteHeight.Entry) : Prop where
  graph : ∃ E : Obj P, ∀ x y, Same p (bSet.pair x y ∈ᴮ E) (earlier G x y)
  domain : ∀ x y q, q ≤ p → (earlier G x y).atCond q → (D x ⊓ D y).atCond q
  strict : ∀ x y q, q ≤ p → (earlier G x y).atCond q → (x =ᴮ y)ᶜ.atCond q
  trans : ∀ x y z q, q ≤ p → (earlier G x y).atCond q → (earlier G y z).atCond q →
    (earlier G x z).atCond q
  linear : ∀ x y q, q ≤ p → (D x ⊓ D y).atCond q →
    (earlier G x y ⊔ (x =ᴮ y ⊔ earlier G y x)).atCond q
  least : ∀ S : Obj P → Value P, ∀ q ≤ p, (⨆ x, D x ⊓ S x).atCond q →
    (⨆ x, D x ⊓ Least G S x).atCond q
  type : ∃ (B : Positions m → Obj P → Value P) (E : Obj P), ListAt p D B ∧
    (∀ b x, Same p (bSet.pair b x ∈ᴮ E) (enumerated B b x)) ∧
    ∀ i j x y q, q ≤ p → (B i x).atCond q → (B j y).atCond q →
      ((x =ᴮ y).atCond q ↔ i = j) ∧ ((earlier G x y).atCond q ↔ i < j)
  good : ∀ A, Same p (query m A (Prefix.formula φ) (fun _ => ⊤)) (segment D G A)
  compare : ∀ x y q, q ≤ p → (hereditary (aleph (m+1)) x).atCond q →
    (hereditary (aleph (m+1)) y).atCond q →
    let H := hereditary (P := P) (aleph (m+1))
    ((comparison m (Catalog.positive full φ) H x y).atCond q ↔ (earlier G x y).atCond q) ∧
    ((comparison m (Catalog.negative full φ) H x y).atCond q ↔ (earlier G x y)ᶜ.atCond q)

theorem ListAt.good (a : ListAt p D G) (c : Certified p G φ) (lev : FiniteLevels P)
    (cap : Collects (aleph m) P) {full : Bool} (scope : InScope p m D full) :
    GoodAt p D G full φ := by
  have bound := fun x q l h => a.bounded c cap (x := x) (q := q) l h
  obtain ⟨B,k,o⟩ := a.order_type cap
  obtain ⟨E,eq⟩ := k.as_function bound
  refine ⟨a.as_relation bound,fun _ _ _ l => a.typed l,fun _ _ _ l => a.different l,
    fun _ _ _ _ l => a.transitive l,fun _ _ _ l h => a.total l h.1 h.2,
    fun S _ l => a.least l S,⟨B,E,k,eq,o⟩,a.segments c lev cap (fun _ _ => rfl),
    fun _ _ _ l => a.signs c lev cap scope l⟩

end Continuum.FiniteHeight.Transfinite
end
