import OmegaAD.ProperCut
import OmegaAD.Quotient
import OmegaAD.Ccc

/-! The three preservation outputs suffice for the final arithmetic
and for our simultaneous club and countable-decision arguments. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Cardinal StationaryName Value Set Preparation
open Neutral.Adjust (Decides kept)
structure Sound (P : Type) [Preorder P] : Prop where
  proper : Moore.PhiTree.Proper P
  nn : Decides P ℵ₁
  cc : ChainCondition (Order.succ ℵ₁) P

namespace Sound
variable {P : Type} [Preorder P] (h : Sound P)
include h

theorem old : Quiet P := proper_quiet h.proper h.nn

theorem points : ClosurePoints ℵ₁ P := by
  intro X hx F one p b
  let _ : Countable X := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hx)
  obtain ⟨q,k,a,l,_,g⟩ := Bound.hit F h.proper one p b Spec.everything
  exact ⟨q,k,a,l,g⟩

theorem preserves : Forcing.Preserves P := by
  intro B st p q _ c z
  apply (some_at ..).mpr
  intro s l
  obtain ⟨r,k,a,g,t,v⟩ := Bound.hit (fun _ : Unit => nextHit c) h.proper
    (fun _ => hit_unique c) s (nat 0) st
  exact ⟨r,k,a,t,closed_hit regular_mu z (k.trans l) g (v ())⟩

theorem cards : Uncollapsed P := by
  intro κ _
  rcases le_or_gt κ ℵ₁ with l|l
  · exact kept h.old l
  exact Moore.Iteration.preserved_above (isRegular_succ aleph0_lt_aleph_one.le)
    (aleph0_lt_aleph_one.trans (Order.lt_succ _)) h.cc (Order.succ_le_iff.mpr l)

theorem ch (hc : Prepare.CH) : Enumerates P ℵ₀ ℵ₁ := by
  obtain ⟨f⟩ : Nonempty (I ≃ Set (Index ℵ₀)) :=
    Cardinal.eq.mp (by rw [mk_set,mk_ord_toType,mk_ord_toType,hc])
  refine ⟨fun j i => Value.const P (i ∈ f j),?_⟩
  intro g p
  obtain ⟨q,k,S,m⟩ := h.nn _ ((mk_ord_toType _).trans_lt aleph0_lt_aleph_one) g p
  obtain ⟨j,rfl⟩ := f.surjective S
  exact ⟨q,k,j,fun i r l => (m i r l).symm⟩

theorem power (s : #P ≤ Forcing.Lambda) : Enumerates P ℵ₁ Forcing.Lambda :=
  Forcing.enumerate h.cc (DenseSize.of_size s)

end Sound
end OmegaAD.CS
