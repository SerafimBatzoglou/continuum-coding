import ContinuumChoice.Hull
import Continuum.BooleanProjections
import Continuum.ChainPreservation

/-! The actual forcing order of a complete subalgebra and comparison of names. -/
namespace ContinuumChoice
open Set Cardinal Continuum Continuum.Value Continuum.BooleanTest
noncomputable section
variable {B : Type} [CompleteBooleanAlgebra B] {D E : Set B} {x y : B}

abbrev Positive (D : Set B) := {x : B // x ∈ D ∧ x ≠ ⊥}

theorem Closed.inhabited [Nontrivial B] (h : Closed D) : Nonempty (Positive D) :=
  ⟨⟨⊤,h.top,top_ne_bot⟩⟩

theorem hit (nle : ¬ x ≤ yᶜ) : x ⊓ y ≠ ⊥ := by
  exact fun eq => nle (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr eq))

theorem hit_cover (h : Closed D) (p : Positive D) (le : p.val ≤ cover D x) :
    x ⊓ p.val ≠ ⊥ := by
  apply hit
  intro dis
  have contra := le.trans (cover_le (h.compl p.property.1) dis)
  exact p.property.2 (disjoint_self.mp (le_compl_iff_disjoint_right.mp contra))

def restrict (h : Closed D) (g : Closed E) (inc : D ⊆ E) : Projection (Positive E) (Positive D) where
  proj p := ⟨cover D p.val,h.cover_mem _,fun eq =>
    p.property.2 (bot_unique ((le_cover _ _).trans eq.le))⟩
  mono := fun p q le => cover_le (h.cover_mem _) ((show p.val ≤ q.val from le).trans (le_cover D q.val))
  lift p q le := by
    have ne := hit_cover h q le
    have m := g.inf p.property.1 (inc q.property.1)
    exact ⟨⟨_,m,ne⟩,show p.val ⊓ q.val ≤ p.val from inf_le_left,
      cover_le q.property.1 inf_le_right⟩

theorem restrict_onto (h : Closed D) (g : Closed E) (inc : D ⊆ E) :
    Function.Surjective (restrict h g inc).proj := by
  intro x
  refine ⟨⟨x.val,inc x.property.1,x.property.2⟩,Subtype.ext ?_⟩
  exact le_antisymm (cover_le x.property.1 le_rfl) (le_cover _ _)

def read (D : Set B) (x : B) : Value (Positive D) := close fun p => p.val ≤ x

theorem read_at (h : Closed D) (hx : x ∈ D) (p : Positive D) :
    (read D x).atCond p ↔ p.val ≤ x := by
  refine ⟨fun hp => ?_,fun le q l => ⟨q,le_rfl,(show q.val ≤ p.val from l).trans le⟩⟩
  by_contra bad
  have ne : p.val ⊓ xᶜ ≠ ⊥ := fun e => bad (disjoint_compl_right_iff.mp (disjoint_iff.mpr e))
  let q : Positive D := ⟨_,h.inf p.property.1 (h.compl hx),ne⟩
  obtain ⟨r,l,m⟩ := hp q (show p.val ⊓ xᶜ ≤ p.val from inf_le_left)
  exact r.property.2 (bot_unique ((le_inf m (show r.val ≤ xᶜ from
    le_trans (show r.val ≤ p.val ⊓ xᶜ from l) inf_le_right)).trans_eq inf_compl_eq_bot))

def inflate (v : Value (Positive D)) : B :=
  ⨆ p : {q : Positive D // v.atCond q}, p.val.val

theorem inflate_mem (h : Closed D) (v : Value (Positive D)) : inflate v ∈ D :=
  h.indexed fun p => p.val.property.1

theorem read_inflate (h : Closed D) (v : Value (Positive D)) :
    read D (inflate v) = v := by
  apply Value.ext
  intro p
  rw [read_at h (inflate_mem h v)]
  refine ⟨fun le => v.regular ?_,fun hp => le_iSup (fun q : {q : Positive D // v.atCond q} =>
    q.val.val) ⟨p,hp⟩⟩
  intro q l
  have exist : ∃ r : {r : Positive D // v.atCond r}, q.val ⊓ r.val.val ≠ ⊥ := by
    by_contra! bad
    have d : Disjoint q.val (inflate v) :=
      disjoint_iSup_iff.mpr fun i => disjoint_iff.mpr (bad i)
    exact q.property.2 (disjoint_self.mp (d.mono_right
      ((show q.val ≤ p.val from l).trans le)))
  obtain ⟨r,ne⟩ := exist
  let s : Positive D := ⟨_,h.inf q.property.1 r.val.property.1,ne⟩
  exact ⟨s,show s.val ≤ q.val from inf_le_left,v.down (show s.val ≤ r.val.val from inf_le_right)
    r.property⟩

theorem inflate_read (h : Closed D) (hx : x ∈ D) : inflate (read D x) = x := by
  refine le_antisymm (iSup_le fun p => (read_at h hx p.val).mp p.property) ?_
  by_cases eq : x = ⊥
  · rw [eq]
    exact bot_le
  let p : Positive D := ⟨x,hx,eq⟩
  exact le_iSup (fun q : {r : Positive D // (read D x).atCond r} => q.val.val)
    ⟨p,(read_at h hx p).mpr le_rfl⟩

theorem restrict_read (h : Closed D) (g : Closed E) (inc : D ⊆ E) (hx : x ∈ D) :
    pull (restrict h g inc) (read D x) = read E x := by
  apply Value.ext
  intro p
  change (read D x).atCond _ ↔ _
  rw [read_at h hx,read_at g (inc hx)]
  exact ⟨fun le => (le_cover D p.val).trans le,cover_le hx⟩

variable {P : Type} [Preorder P] {A : Set (Value P)}

theorem somewhere {v : Value P} (ne : v ≠ ⊥) : ∃ p, v.atCond p := by
  by_contra! no
  exact ne (bot_unique (fun p hp => (no p hp).elim))

theorem positive_nonempty [Nonempty P] (h : Closed A) : Nonempty (Positive A) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨⟨⊤,h.top,fun eq => (show (⊤ : Value P) ≤ ⊥ from eq.le) p trivial⟩⟩

def project (h : Closed A) : Projection P (Positive A) where
  proj p := ⟨_,h.cover_mem (cone p),fun eq => le_cone.mp ((le_cover _ _).trans eq.le)⟩
  mono := by
    intro p q pq
    have co : cone p ≤ cone q := le_cone.mpr fun _ l => ⟨_,le_rfl,l.trans pq⟩
    exact cover_le (h.cover_mem _) (co.trans (le_cover _ _))
  lift p x le := by
    obtain ⟨r,hr,hx⟩ := somewhere (hit_cover h x le)
    obtain ⟨s,sr,sp⟩ := hr r le_rfl
    exact ⟨s,sp,cover_le x.property.1 (le_cone.mpr (x.val.down sr hx))⟩

theorem project_read (h : Closed A) {x : Value P} (hx : x ∈ A) :
    pull (project h) (read A x) = x := by
  apply Value.ext
  intro p
  change (read A x).atCond ((project h).proj p) ↔ _
  rw [read_at h hx,← le_cone]
  exact ⟨fun le => (le_cover _ _).trans le,cover_le hx⟩

theorem project_inflate (h : Closed A) (v : Value (Positive A)) :
    pull (project h) v = inflate v := by
  have e := project_read h (inflate_mem h v)
  rwa [read_inflate h] at e

theorem positive_cc {κ : Cardinal.{0}} (cc : ChainCondition κ P) (h : Closed A) :
    ChainCondition κ (Positive A) := by
  intro f
  choose p hp using fun i => somewhere (f i).property.2
  obtain ⟨i,j,ne,s,si,sj⟩ := cc p
  exact ⟨i,j,ne,(project h).proj s,cover_le (f i).property.1
    (le_cone.mpr ((f i).val.down si (hp i))),cover_le (f j).property.1
    (le_cone.mpr ((f j).val.down sj (hp j)))⟩

end
end ContinuumChoice
