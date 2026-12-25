module

public import Continuum.Table
public import Continuum.Product

/-! # The table forcing, support extension and two-condition amalgamation -/

@[expose] public section
namespace Continuum.Table
open Set Cardinal

variable {ρ : Cardinal.{0}} {d : Address ρ → Bool}

abbrev Cell (ρ : Cardinal.{0}) := Index ρ × Index ρ × Bool

def Functional (s : Set (Cell ρ)) : Prop :=
  ∀ x y a b, (x,y,a) ∈ s → (x,y,b) ∈ s → a = b

noncomputable def mark (d : Address ρ → Bool) (x : Index ρ) (b : Address ρ) : Cell ρ :=
  (x,column (enumeration b) x,d b)

/-- Partial data before appending a common top. -/
@[ext] structure Data (d : Address ρ → Bool) where
  ink : Set (Cell ρ)
  visits : Address ρ → Set (Index ρ)
  small : #ink < ρ
  functional : Functional ink
  writes : ∀ b, ∀ x ∈ visits b, mark d x b ∈ ink

def Data.support (p : Data d) : Set (Address ρ) := {b | (p.visits b).Nonempty}

/-- Old rows are immutable, even at previously blank cells. -/
@[ext] structure Cond (d : Address ρ → Bool) extends Data d where
  height : Index ρ
  few : #toData.support < ρ
  bound : ∀ c ∈ ink, c.1 ≤ height
  closed : ∀ b, DirSupClosed (visits b)
  top : ∀ b ∈ toData.support, height ∈ visits b
  separates : Separates toData.support height

namespace Cond
variable {p q : Cond d}

theorem below (p : Cond d) {b : Address ρ} {x} (hx : x ∈ p.visits b) :
    x ≤ p.height := p.bound _ (p.writes b x hx)

structure Ext (q p : Cond d) : Prop where
  height : p.height ≤ q.height
  rows : ∀ c : Cell ρ, c.1 ≤ p.height → (c ∈ q.ink ↔ c ∈ p.ink)
  ends : ∀ b ∈ p.support, ∀ x ≤ p.height, x ∈ q.visits b ↔ x ∈ p.visits b

theorem Ext.ink (h : Ext q p) : p.ink ⊆ q.ink :=
  fun _ hx => (h.rows _ (p.bound _ hx)).mpr hx

theorem Ext.visits (h : Ext q p) (b : Address ρ) : p.visits b ⊆ q.visits b :=
  fun x hx => (h.ends b ⟨x,hx⟩ x (p.below hx)).mpr hx

theorem Ext.support (h : Ext q p) : p.support ⊆ q.support :=
  fun b hb => Set.Nonempty.mono (h.visits b) hb

instance : PartialOrder (Cond d) where
  le := Ext
  le_refl _ := ⟨le_rfl,fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  le_trans _ _ _ h k :=
    ⟨k.height.trans h.height,fun _ hx => (h.rows _ (hx.trans k.height)).trans (k.rows _ hx),
      fun b hb _ hx => (h.ends b (k.support hb) _ (hx.trans k.height)).trans (k.ends b hb _ hx)⟩
  le_antisymm _ _ h k := Cond.ext (Subset.antisymm k.ink h.ink)
    (funext fun b => Subset.antisymm (k.visits b) (h.visits b))
      (le_antisymm k.height h.height)

end Cond

/-- Below h all closed-set limits have already been filled. There may be
a missing limit at h itself. -/
def Ready (p : Data d) (h : Index ρ) : Prop :=
  (∀ c ∈ p.ink, c.1 < h) ∧ ∀ b, ∀ t ⊆ p.visits b, t.Nonempty →
    ∀ y < h, IsLUB t y → y ∈ p.visits b

namespace Data
variable {p : Data d} {S : Set (Address ρ)} {h : Index ρ}

theorem finish (reg : RegularHeight ρ) (ready : Ready p h)
    (sub : p.support ⊆ S) (small : #S < ρ) (sep : Separates S h) :
    ∃ q : Cond d, q.height = h ∧ q.support = S ∧
      q.ink = p.ink ∪ mark d h '' S ∧
      ∀ b x, x ∈ q.visits b ↔ x ∈ p.visits b ∨ (b ∈ S ∧ x = h) := by
  let v (b : Address ρ) := p.visits b ∪ {x | b ∈ S ∧ x = h}
  have supp (b) : (v b).Nonempty ↔ b ∈ S := by
    constructor
    · rintro ⟨x,hx|hx⟩
      · exact sub ⟨x,hx⟩
      · exact hx.1
    · exact fun hb => ⟨h,Or.inr ⟨hb,rfl⟩⟩
  have old (b) (x) (hx : x ∈ p.visits b) : x < h := ready.1 _ (p.writes b x hx)
  have new (c) (hc : c ∈ mark d h '' S) : c.1 = h := by
    obtain ⟨b,_,rfl⟩ := hc
    rfl
  have func : Functional (p.ink ∪ mark d h '' S) := by
    rintro x y a b (ha|ha) (hb|hb)
    · exact p.functional _ _ _ _ ha hb
    · exact ((ready.1 _ ha).ne (new (x,y,b) hb)).elim
    · exact ((ready.1 _ hb).ne (new (x,y,a) ha)).elim
    · obtain ⟨i,hi,ei⟩ := ha
      obtain ⟨j,hj,ej⟩ := hb
      have e : column (enumeration i) h = column (enumeration j) h :=
        (congrArg (fun c : Cell ρ => c.2.1) ei).trans (congrArg (fun c => c.2.1) ej).symm
      have ij : i = j := congrArg Subtype.val (sep.injective (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) e)
      subst j
      exact congrArg (fun c : Cell ρ => c.2.2) (ei.symm.trans ej)
  let z : Data d := {
    ink := p.ink ∪ mark d h '' S
    visits := v
    small := (mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt reg.unct.le p.small (mk_image_le.trans_lt small))
    functional := func
    writes := by
      rintro b x (hx|⟨hb,rfl⟩)
      · exact Or.inl (p.writes b _ hx)
      · exact Or.inr (mem_image_of_mem _ hb) }
  have es : z.support = S := Set.ext supp
  have cl (b) : DirSupClosed (v b) := by
    intro t ht ne _ y lub
    have up : y ≤ h := by
      apply lub.2
      intro x hx
      rcases ht hx with mem|mem
      · exact (old _ _ mem).le
      · exact mem.2.le
    rcases up.eq_or_lt with eq|lt
    · exact Or.inr ⟨(supp b).mp (ne.mono ht),eq⟩
    · refine Or.inl (ready.2 b t ?_ ne y lt lub)
      intro x hx
      exact (ht hx).resolve_right (fun h' => ((lub.1 hx).trans_lt lt).ne h'.2)
  let q : Cond d := {
    toData := z
    height := h
    few := es.symm ▸ small
    bound := by
      rintro c (hc|hc)
      · exact (ready.1 _ hc).le
      · exact (new _ hc).le
    closed := cl
    top := fun b hb => Or.inr ⟨(supp b).mp hb,rfl⟩
    separates := es.symm ▸ sep }
  exact ⟨q,rfl,es,rfl,fun _ _ => Iff.rfl⟩

end Data

theorem directed (s : Set (Index ρ)) : DirectedOn (· ≤ ·) s := by
  intro x hx y hy
  rcases le_total x y with h|h
  · exact ⟨y,hy,h,le_rfl⟩
  · exact ⟨x,hx,le_rfl,h⟩

def Data.Agrees (z : Data d) (p : Cond d) : Prop :=
  (∀ c : Cell ρ, c.1 ≤ p.height → (c ∈ z.ink ↔ c ∈ p.ink)) ∧
    ∀ b ∈ p.support, ∀ x ≤ p.height, x ∈ z.visits b ↔ x ∈ p.visits b

theorem Data.Agrees.extended {z : Data d} {p q : Cond d} (a : z.Agrees p)
    (lt : p.height < q.height) (s : Set (Address ρ))
    (ink : q.ink = z.ink ∪ mark d q.height '' s)
    (vis : ∀ b x, x ∈ q.visits b ↔ x ∈ z.visits b ∨ (b ∈ s ∧ x = q.height)) :
    q ≤ p := by
  refine ⟨lt.le, ?_, ?_⟩
  · intro c hc
    rw [ink, mem_union, a.1 _ hc]
    apply or_iff_left_of_imp
    rintro ⟨b,_,rfl⟩
    exact (lt.not_ge hc).elim
  · intro b hb x hx
    rw [vis, a.2 b hb _ hx]
    exact or_iff_left_of_imp (fun e => ((hx.trans_lt lt).ne e.2).elim)

namespace Cond

theorem raise (reg : RegularHeight ρ) (p : Cond d) (s : Set (Address ρ)) (sz : #s < ρ)
    (k : Index ρ) : ∃ q ≤ p, s ⊆ q.support ∧ k < q.height := by
  let _ := reg.no_max
  have small := (mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt reg.unct.le p.few sz)
  obtain ⟨C,hc,sep⟩ := separates_club reg small
  obtain ⟨h,⟨mem,lt⟩,_⟩ := (hc.inter_Ioi (max k p.height)).isCofinal k
  obtain ⟨hk,hp⟩ := max_lt_iff.mp (show max k p.height < h from lt)
  have r : Ready p.toData h :=
    ⟨fun _ hx => (p.bound _ hx).trans_lt hp, fun b t sub ne _ _ lub =>
      p.closed b sub ne (directed t) lub⟩
  obtain ⟨q,eq,supp,ink,vis⟩ := Data.finish reg r subset_union_left small (sep h mem)
  subst h
  have ag : p.toData.Agrees p := ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  exact ⟨q,ag.extended hp _ ink vis,supp.symm ▸ subset_union_right,hk⟩

theorem activate (reg : RegularHeight ρ) (p : Cond d) (b : Address ρ) (k : Index ρ) :
    ∃ q ≤ p, b ∈ q.support ∧ k < q.height := by
  obtain ⟨q,le,sub,lt⟩ := raise reg p {b} (by rw [mk_singleton]; exact one_lt_aleph0.trans reg.unct) k
  exact ⟨q,le,sub (mem_singleton _),lt⟩

theorem amalgamate (reg : RegularHeight ρ) (p q : Cond d)
    (len : p.height = q.height) (eq : p.ink = q.ink)
    (same : ∀ b ∈ p.support ∩ q.support, p.visits b = q.visits b) :
    Compatible p q := by
  let _ := reg.no_max
  let z : Data d := {
    ink := p.ink
    visits b := p.visits b ∪ q.visits b
    small := p.small
    functional := p.functional
    writes := by
      rintro b x (hx|hx)
      · exact p.writes b _ hx
      · rw [eq]
        exact q.writes b _ hx }
  have sz := (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt reg.unct.le p.few q.few)
  obtain ⟨C,hc,sep⟩ := separates_club reg sz
  obtain ⟨h,⟨mem,lt⟩,_⟩ := (hc.inter_Ioi p.height).isCofinal p.height
  have sub : z.support ⊆ p.support ∪ q.support := by
    rintro b ⟨x,hx|hx⟩
    · exact Or.inl ⟨x,hx⟩
    · exact Or.inr ⟨x,hx⟩
  have ready : Ready z h :=
    ⟨fun _ hx => (p.bound _ hx).trans_lt lt,fun b t ht ne _ _ lub =>
      ((p.closed b).union (q.closed b)) ht ne (directed t) lub⟩
  have ap : z.Agrees p := by
    refine ⟨fun _ _ => Iff.rfl, fun b hb x _ => or_iff_left_of_imp (fun hx => ?_)⟩
    rwa [same b ⟨hb,x,hx⟩]
  have aq : z.Agrees q := by
    refine ⟨fun _ _ => Set.ext_iff.mp eq _, fun b hb x _ => or_iff_right_of_imp (fun hx => ?_)⟩
    rwa [← same b ⟨⟨x,hx⟩,hb⟩]
  obtain ⟨r,eh,_,ink,vis⟩ := Data.finish reg ready sub sz (sep h mem)
  subst h
  exact ⟨r,ap.extended lt _ ink vis,aq.extended (len ▸ lt) _ ink vis⟩

theorem nonempty (reg : RegularHeight ρ) (d : Address ρ → Bool) : Nonempty (Cond d) := by
  obtain ⟨x⟩ := Index.nonempty reg.unct.le
  have sz {X : Type} : #(∅ : Set X) < ρ := by
    simpa using (aleph0_pos.trans reg.unct)
  exact ⟨{
    ink := ∅
    visits _ := ∅
    small := sz
    functional := fun _ _ _ _ h => h.elim
    writes := fun _ _ h => h.elim
    height := x
    few := by simpa [Data.support] using sz (X := Address ρ)
    bound := fun _ h => h.elim
    closed := fun _ _ sub ne => (ne.mono sub).ne_empty rfl |>.elim
    top := fun _ h => (h.ne_empty rfl).elim
    separates := fun _ h => (h.ne_empty rfl).elim }⟩

end Cond
end Continuum.Table
