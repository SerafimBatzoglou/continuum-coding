module

public import Continuum.TableForcing

/-! # Directed limits of small families of table conditions -/

@[expose] public section
namespace Continuum.Table
open Cardinal Set

variable {ρ : Cardinal.{0}} {d : Address ρ → Bool} {I : Type}

namespace Cond
variable (p : I → Cond d) (dir : Directed (· ≥ ·) p)

noncomputable def entries := ⋃ i, (p i).ink
noncomputable def points (b : Address ρ) := ⋃ i, (p i).visits b
noncomputable def active := ⋃ i, (p i).support

theorem active_iff {b : Address ρ} : b ∈ active p ↔ (points p b).Nonempty := by
  simp [active,points,Data.support]

include dir

theorem functional_entries : Functional (entries p) := by
  intro x y a b ha hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := mem_iUnion.mp hb
  obtain ⟨k,ki,kj⟩ := dir i j
  exact (p k).functional _ _ _ _ (Ext.ink ki hi) (Ext.ink kj hj)

theorem row_at (i : I) (c : Cell ρ) (le : c.1 ≤ (p i).height) :
    c ∈ entries p ↔ c ∈ (p i).ink := by
  refine ⟨fun h => ?_,fun hx => mem_iUnion.mpr ⟨i,hx⟩⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  obtain ⟨_,ki,kj⟩ := dir i j
  exact (Ext.rows ki c le).mp (Ext.ink kj hj)

theorem point_at (i : I) (b : Address ρ) (hb : b ∈ (p i).support)
    (x : Index ρ) (le : x ≤ (p i).height) :
    x ∈ points p b ↔ x ∈ (p i).visits b := by
  refine ⟨fun h => ?_,fun hx => mem_iUnion.mpr ⟨i,hx⟩⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  obtain ⟨_,ki,kj⟩ := dir i j
  exact (Ext.ends ki b hb x le).mp (Ext.visits kj b hj)

theorem above_active {x : Index ρ} {b : Address ρ} (hb : b ∈ active p)
    (ex : ∃ i, x ≤ (p i).height) :
    ∃ i, b ∈ (p i).support ∧ x ≤ (p i).height := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  obtain ⟨j,hj⟩ := ex
  obtain ⟨k,ki,kj⟩ := dir i j
  exact ⟨k, Ext.support ki hi, hj.trans (Ext.height kj)⟩

theorem limit_mem (b : Address ρ) {s : Set (Index ρ)} (sub : s ⊆ points p b)
    (ne : s.Nonempty) {x : Index ρ} (lub : IsLUB s x) (ex : ∃ i, x ≤ (p i).height) :
    x ∈ points p b := by
  obtain ⟨i,hb,hi⟩ := above_active p dir ((active_iff p).mpr (ne.mono sub)) ex
  apply (point_at p dir i b hb _ hi).mpr
  exact (p i).closed b (fun y hy =>
    (point_at p dir i b hb y ((lub.1 hy).trans hi)).mp (sub hy)) ne (directed s) lub

omit dir in
theorem writes_entries (b : Address ρ) (x : Index ρ) (hx : x ∈ points p b) :
    mark d x b ∈ entries p := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,(p i).writes b x hi⟩

omit dir in
theorem initial_mono {b : Address ρ} {x y : Index ρ} (le : x ≤ y) :
    initial (enumeration b) x ⊆ initial (enumeration b) y :=
  image_mono (Iio_subset_Iio le)

/-- Each ordered pair of active indices satisfies separation at the
supremum. For each earlier enumerated position take a common extension
that already contains both indices and reaches past that position. -/
theorem separated {h : Index ρ} (lub : IsLUB (range fun i => (p i).height) h) :
    Separates (active p) h := by
  intro b hb c hc lt
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  obtain ⟨j,hj⟩ := mem_iUnion.mp hc
  obtain ⟨k,ki,kj⟩ := dir i j
  have bk := Ext.support ki hi
  have ck := Ext.support kj hj
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,⟨l,rfl⟩,gt,_⟩ := lub.exists_between hx
    obtain ⟨m,mk,ml⟩ := dir k l
    have sub := ((p m).separates _ (Ext.support mk bk) _ (Ext.support mk ck) lt).1
    exact initial_mono (b := c) (lub.1 (mem_range_self m))
      (sub ⟨x,gt.trans_le (Ext.height ml),rfl⟩)
  · exact initial_mono (b := c) (lub.1 (mem_range_self k))
      (((p k).separates b bk c ck lt).2)

theorem lower_at (reg : RegularHeight ρ) (small : #I < ρ)
    {h : Index ρ} (lub : IsLUB (range fun i => (p i).height) h) : ∃ q, ∀ i, q ≤ p i := by
  let z : Data d := {
    ink := entries p
    visits := points p
    small := (card_iUnion_lt_iff_forall_of_isRegular reg.reg small).mpr (fun i => (p i).small)
    functional := functional_entries p dir
    writes := writes_entries p }
  have act : z.support = active p := Set.ext fun _ => (active_iff p).symm
  have sz : #(active p) < ρ :=
    (card_iUnion_lt_iff_forall_of_isRegular reg.reg small).mpr (fun i => (p i).few)
  have le (i : I) : (p i).height ≤ h := lub.1 (mem_range_self i)
  have ag (i : I) : z.Agrees (p i) := ⟨row_at p dir i, point_at p dir i⟩
  have sep : Separates z.support h := act.symm ▸ separated p dir lub
  by_cases ex : ∃ i, h = (p i).height
  · obtain ⟨i,eq⟩ := ex
    have bd (c) (hc : c ∈ entries p) : c.1 ≤ h := by
      obtain ⟨k,hk⟩ := mem_iUnion.mp hc
      exact ((p k).bound _ hk).trans (le k)
    have cl (b) : DirSupClosed (points p b) := by
      intro t ht ne _ x hx
      have xh : x ≤ h := by
        apply hx.2
        intro y hy
        exact bd _ (writes_entries p b y (ht hy))
      exact limit_mem p dir b ht ne hx ⟨i,xh.trans_eq eq⟩
    have top (b) (hb : b ∈ z.support) : h ∈ points p b := by
      obtain ⟨k,hk,ge⟩ := above_active p dir ((active_iff p).mpr hb) ⟨i,eq.le⟩
      exact mem_iUnion.mpr ⟨k, (le_antisymm (le k) ge) ▸ (p k).top b hk⟩
    let q : Cond d := ⟨z,h,by rwa [act],bd,cl,top,sep⟩
    exact ⟨q,fun j => ⟨le j,(ag j).1,(ag j).2⟩⟩
  · have lt (i) : (p i).height < h := (le i).lt_of_ne (fun eq => ex ⟨i,eq.symm⟩)
    have r : Ready z h := by
      constructor
      · intro c hc
        obtain ⟨i,hi⟩ := mem_iUnion.mp hc
        exact ((p i).bound _ hi).trans_lt (lt i)
      · intro b t ht ne y hy l
        obtain ⟨_,⟨i,rfl⟩,gt,_⟩ := lub.exists_between hy
        exact limit_mem p dir b ht ne l ⟨i,gt.le⟩
    obtain ⟨q,eq,_,ink,vis⟩ := Data.finish reg r Subset.rfl (by rwa [act]) sep
    subst h
    exact ⟨q, fun i => (ag i).extended (lt i) _ ink vis⟩

theorem lower (reg : RegularHeight ρ) (small : #I < ρ) : ∃ q, ∀ i, q ≤ p i := by
  let heights := range fun i => (p i).height
  have bd : BddAbove heights := BddAbove.of_not_isCofinal fun co =>
    (small.not_ge (reg.cof_eq.symm.le.trans ((Order.cof_le co).trans mk_range_le)))
  obtain ⟨h,hb,least⟩ := wellFounded_lt.has_min (upperBounds heights) bd
  exact lower_at p dir reg small ⟨hb,fun _ ht => le_of_not_gt (least _ ht)⟩

omit dir in
noncomputable def unionTable : Table ρ := by
  classical
  exact fun x y => if (x,y,true) ∈ entries p then some true
    else if (x,y,false) ∈ entries p then some false else none

theorem unionTable_mem {x y : Index ρ} {a : Bool} (ha : (x,y,a) ∈ entries p) :
    unionTable p x y = some a := by
  cases a with
  | true => simp [unionTable,ha]
  | false =>
    have no : (x,y,true) ∉ entries p := fun yes =>
      Bool.false_ne_true (functional_entries p dir _ _ _ _ ha yes)
    simp [unionTable,ha,no]

/-- This is exactly the set of dense requirements supplied by activate. -/
def Meets : Prop :=
  ∀ b : Address ρ, ∀ k : Index ρ, ∃ i, b ∈ (p i).support ∧ k < (p i).height

theorem reads (meets : Meets p) (b : Address ρ) : Read (unionTable p) b (d b) := by
  refine ⟨enumeration b, points p b, ⟨?_,?_⟩, ?_⟩
  · intro s sub ne _ x lub
    obtain ⟨i,_,lt⟩ := meets b x
    exact limit_mem p dir b sub ne lub ⟨i,lt.le⟩
  · intro k
    obtain ⟨i,hb,lt⟩ := meets b k
    exact ⟨_,mem_iUnion.mpr ⟨i,(p i).top b hb⟩,lt.le⟩
  · exact fun x hx => unionTable_mem p dir (writes_entries p _ _ hx)

theorem exact_read (reg : RegularHeight ρ) (meets : Meets p) (b : Address ρ) (v : Bool) :
    Read (unionTable p) b v ↔ v = d b :=
  ⟨fun h => h.unique reg (reads p dir meets b), fun e => e.symm ▸ reads p dir meets b⟩

end Cond
end Continuum.Table
