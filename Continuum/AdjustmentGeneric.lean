import Continuum.AdjustmentTransfer

/-! # The generic list on the two-step order and its collapse of all label codes -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open BooleanTest Iteration.Final
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {m n : ℕ}

variable {i j : ℕ}

namespace Step
variable (s : StageData P i)

def listed (k : Next (width i)) (j : Index (height i)) := Value.close fun a : Step s =>
  ∃ t, (k,t) ∈ a.data.graph ∧ (decode s t j).atCond a.prev

theorem listed_at {a : Step s} {k t} (h : (k,t) ∈ a.data.graph) (j : Index (height i)) :
    Same a (listed s k j) (pull (prior s) (decode s t j)) := by
  intro b l
  constructor
  · intro g
    apply Value.regular
    intro c u
    obtain ⟨r,v,x,d,m⟩ := g c u
    obtain ⟨y,e,z⟩ := (v.trans (u.trans l)).2 k t h
    obtain rfl := r.data.single e d
    exact ⟨r,v,(z j r.prev le_rfl).mp m⟩
  · intro g c u
    obtain ⟨r,e,z⟩ := (u.trans l).2 k t h
    exact ⟨c,le_rfl,r,e,(z j c.prev le_rfl).mpr ((decode s t j).down u.1 g)⟩

theorem write (a : Step s) (x : BitsAt P i) :
    ∃ b ≤ a, ∃ k, ∀ j, Same b (listed s k j) (pull (prior s) (x j)) := by
  obtain ⟨q,l,k,g⟩ := Adjust.hit (infinite i) a.data (encode s x)
  let b : Step s := ⟨a.prev,q⟩
  refine ⟨b,⟨le_rfl,fun _ t h => ⟨t,l h,fun _ _ _ => Iff.rfl⟩⟩,k,fun j => ?_⟩
  have e := listed_at s (a := b) g j
  rwa [decode_encode] at e

theorem arithmetic : Enumerates (Step s) (height i) (height (i+1)) := by
  refine ⟨listed s,fun x p => ?_⟩
  obtain ⟨q,l,b,h⟩ := noNew s ((mk_ord_toType _).le.trans (height_le _)) x p
  obtain ⟨a,k,j,e⟩ := write s q b
  exact ⟨a,k.trans l,j,fun z r u => (e z r u).trans (h z r (u.trans k)).symm⟩

include s in
theorem many {J : Type} (sz : #J ≤ width (i+1)) :
    ∃ a : J → BitsAt P i, ∀ x y p, (∀ k, Same p (a x k) (a y k)) → x = y := by
  obtain ⟨h⟩ := s.collapsed i le_rfl (Index (width i)) (mk_ord_toType _).le
  obtain ⟨e⟩ : Nonempty (J ↪ Set (Index (width i))) := (le_def _ _).mp (by
    rw [mk_set,show #(Index (width i)) = width i from mk_ord_toType _]; exact sz)
  let b (x : J) (k : Index (width i)) := Value.const P (k ∈ e x)
  refine ⟨fun x => h.select (b x),fun x y p g => e.injective (Set.ext fun k => ?_)⟩
  obtain ⟨q,l,j,t⟩ := h.onto k p
  exact (h.eval t (b x)).symm.trans ((g j q l).trans (h.eval t (b y)))

theorem collapsed {J : Type} (sz : #J ≤ width (i+1)) :
    Nonempty (Hits (Step s) (height (i+1)) J) := by
  obtain ⟨a,apart⟩ := many s sz
  let R (k : Next (width i)) (x : J) :=
    ⨅ j, reads (listed s k j) (BooleanTest.lit (pull (prior s) (a x j)))
  refine ⟨⟨R,?_,?_⟩⟩
  · intro k x y p c d
    apply apart x y p.prev
    intro j
    have X := (reads_iff ..).mp ((all_at ..).mp c j)
    have Y := (reads_iff ..).mp ((all_at ..).mp d j)
    exact reflect (prior s) (r := p) fun q l => (X q l).symm.trans (Y q l)
  · intro x p
    obtain ⟨q,l,k,t⟩ := write s p (a x)
    exact ⟨q,l,k,(all_at ..).mpr fun j => (reads_iff ..).mpr (t j)⟩

end Step

end Continuum.Preparation.Batch
end
