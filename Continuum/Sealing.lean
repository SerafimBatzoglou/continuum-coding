module

public import Continuum.SealStep

/-! # Sealing every product on fewer than θ coordinates

The last level consists exactly of the tracked paths. Every later
decision is compatible with a tuple of these paths and therefore has
index in the range of the θ-stage schedule.
-/

@[expose] public section
noncomputable section
namespace Continuum.Sealing
open Cardinal Set Stem Approx

variable {θ ρ : Cardinal.{0}} {I : Type} {A : Arithmetic θ ρ}
  {u : Set I} {p₀ : J A I}

namespace Track

variable (r : Index θ → Track u A)
  (desc : ∀ j k, j < k → (r k).Continues (r j) j)
  (cov : ∀ t, (r t).Covers t)

include desc in
theorem anti : Antitone fun t => (r t).p := by
  intro a b e
  rcases e.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact (desc _ _ lt).1

include desc in
theorem path (i : u) (l : Label θ) :
    ∃ x, Path (fun t => (r t).p.val i.val) x ∧
      ∀ t, l.1 ≤ t → Fits x ((r t).node i l) := by
  let S := {s | ∃ t, l.1 ≤ t ∧ s = (r t).node i l}
  have ch : Chain S := by
    rintro _ ⟨a,m,rfl⟩ _ ⟨b,n,rfl⟩ eq
    rcases lt_trichotomy a b with lt|e|lt
    · exact (desc _ _ lt).2 _ _ m
    · rw [e]
    · exact (self _).compare ((desc _ _ lt).2 _ _ n).2 eq
  have fit (t) (lt : l.1 ≤ t) := ch.through
    (show (r t).node i l ∈ S from ⟨t,lt,rfl⟩)
  refine ⟨unionPath S,?_,fit⟩
  intro t
  let b := max t l.1
  have h := anti r desc (show t ≤ b from le_max_left _ _) i.val
  have eq := (r b).high i l
  have top := (fit b (le_max_right _ _)).eq
  rw [eq] at top
  apply (h.2 _ le_rfl).mp
  apply downward _ (cut_le _ h.1)
  rw [top]
  exact (r b).mem _ _

include desc cov in
theorem finish (i : u) :
    ∃ a : Approx θ ρ, (∀ t, a ≤ (r t).p.val i.val) ∧
      ∀ b ≤ a, ∀ s ∈ b.body, ∃ l : Label θ, ∀ t, l.1 ≤ t →
        Compatible s ((r t).node i l) := by
  let p := fun t => (r t).p.val i.val
  have dec : Antitone p := fun _ _ le => anti r desc le i.val
  choose x ok fit using path r desc i
  have size : #(range x) ≤ θ := by
    apply mk_range_le.trans
    unfold Label Index
    simp only [mk_prod,lift_id,mk_ord_toType,mul_eq_self A.reg.aleph0_le,le_refl]
  have cover : Approx.Covers p (range x) := by
    apply covers_of_nodes A.reg dec
    intro s hs
    obtain ⟨t,m⟩ := mem_iUnion.mp hs
    obtain ⟨b,hb⟩ := cov t i s m
    exact ⟨x (t,b),mem_range_self _,(fit (t,b) t le_rfl).down hb⟩
  let levels := range fun t => (p t).height
  obtain ⟨c,hc⟩ := A.high.strict_bound ((mk_ord_toType _).trans_lt A.lt)
    (fun t => (p t).height)
  have bd : BddAbove levels := ⟨c,by rintro _ ⟨t,rfl⟩; exact (hc t).le⟩
  obtain ⟨h,hh,least⟩ := wellFounded_lt.has_min (upperBounds levels) bd
  have lub : IsLUB levels h := ⟨hh,fun _ ht => le_of_not_gt (least _ ht)⟩
  obtain ⟨a,le,ht,top⟩ := cap p A.reg lub (by rintro _ ⟨l,rfl⟩; exact ok l) size cover
  refine ⟨a,le,?_⟩
  rintro b ba s ⟨sh,y,hy,fs⟩
  obtain ⟨_,z,hz,g⟩ := (ba.2 (cut y a.height) le_rfl).mp (project hy ba.1)
  rw [top] at hz
  obtain ⟨_,⟨l,rfl⟩,rfl⟩ := hz
  have e : y ∩ Iio h = x l ∩ Iio h := by
    change (x l ∩ Iio h) ∩ Iio a.height = y ∩ Iio a.height at g
    rw [ht,inter_assoc,inter_self] at g
    exact g.symm
  refine ⟨l,fun t m => ?_⟩
  have height : ((r t).node i l).ht ≤ h := by
    rw [(r t).high]; exact hh (mem_range_self t)
  have fy := (fit l t m).lower (show Fits y (cut (x l) h) from e) height
  exact ⟨cut y b.height,fs.above sh,fy.above (height.trans (ht ▸ ba.1))⟩

end Track
/-- No decision system for a ρ-sized antichain can exist, on any cone. -/
theorem Decisions.impossible (B : Decisions u p₀) (small : #u < θ) : False := by
  obtain ⟨f,sched⟩ := schedule A small
  obtain ⟨r,good,desc⟩ := Track.run B f
  choose idx lock using fun t => (good t).2.2
  choose a below follows using Track.finish r desc (fun t => (good t).2.1)
  have anti := Track.anti r desc
  have sz := (mk_ord_toType _).trans_lt A.lt
  obtain ⟨p,le⟩ := J.lower _ sz anti.directed_ge
  obtain ⟨q,onU,offU⟩ := p.replace (small.trans A.lt) a
  have lower (t) : q ≤ (r t).p := by
    intro i
    by_cases h : i ∈ u
    · exact (onU ⟨i,h⟩).le.trans (below _ t)
    · exact (offU i h).le.trans (le t i)
  obtain ⟨o⟩ := Index.nonempty A.reg.aleph0_le
  have onto : Function.Surjective idx := by
    intro j
    obtain ⟨b,hb,y,d⟩ := B.dense j q ((lower o).trans (good o).1)
    choose g hg using fun i : u => follows i (b.val i.val)
      ((hb _).trans (onU i).le) (y i) (B.present d i)
    obtain ⟨t,eq,lt⟩ := sched g
    have old : ∀ i, (f t i).1 < t := by rw [eq]; exact lt
    refine ⟨t,(lock t old j y b (hb.trans (lower t)) d ?_).symm⟩
    rw [eq]
    choose w l m using fun i => hg i t (lt i).le
    exact ⟨w,l,m⟩
  exact sz.not_ge ((mk_ord_toType _).ge.trans (mk_le_of_surjective onto))

end Continuum.Sealing
end
