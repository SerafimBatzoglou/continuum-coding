import SingularAdaptCount
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open TableOrder.Sheet (slot slot_inj thin_slots)
open Board (Track Pattern times)
variable {L : Signal.Data I P}

def rebase (a : Board L) (p : P) : Board L := {a with base := p}

theorem rebase_le {a : Board L} (l : p ≤ a.base) : rebase a p ≤ a :=
  ⟨l,Subset.rfl,Subset.rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,fun x u _ _ => ⟨x,u,rfl⟩,
    fun _ d f => (f d).elim⟩

theorem boardRestricts : Restricts (Board.head L) := by
  intro x p l
  exact ⟨rebase x p,rebase_le l,rfl,fun _ d k =>
    ⟨k,d.more,d.longer,d.prior,d.same,d.onto,d.commit⟩⟩

def spot (a : Board L) : (↥a.s) ↪ Ix ℵ₀ where
  toFun x := slot le_rfl a.s (le_aleph0_iff_set_countable.mpr a.tiny) x.val
  inj' := fun _ _ e => Subtype.ext (slot_inj le_rfl a.s _ (Subtype.property _) (Subtype.property _) e)

def profile (a : Board L) : Ix ℵ₀ → Track :=
  Function.extend (spot a) (fun x => a.walk x.val) (fun _ => a.walk a.active.choose)

theorem profile_eq (a : Board L) (x : ↥a.s) : profile a (spot a x) = a.walk x.val :=
  (spot a).injective.extend_apply _ _ _

theorem boardThin (h : width 1 ≤ τ) (cap : τ ^ ℵ₀ ≤ τ) :
    ThinDense (Board.head L) (Order.succ τ) := by
  refine ⟨univ,fun x => ⟨x,trivial,le_rfl⟩,?_⟩
  intro J g _ big
  have n (j : J) : #((g j).s) < ℵ₁ :=
    (le_aleph0_iff_set_countable.mpr (g j).tiny).trans_lt aleph0_lt_aleph_one
  have b : #(Ix ℵ₀ → Track) ≤ τ := by
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
    exact (power_le_power_right (trackBound h cap)).trans cap
  obtain ⟨T,u,v⟩ := thin_slots le_rfl succ_aleph0.symm (fun j => (g j).s) n
    (fun j => ((g j).code,profile (g j))) (times ((infinite 1).trans h) (patternBound h cap) b)
    cap (firstLe.trans h) (Order.succ_le_iff.mp big)
  refine ⟨T,Order.succ_le_iff.mpr u,?_⟩
  intro i x j y p l k
  obtain ⟨c,d⟩ := v i x j y
  obtain ⟨e,m⟩ := Prod.mk.inj c
  have t : Compatible (rebase (g i) p) (rebase (g j) p) := by
    apply Board.fromCode (p := rebase (g i) p) (q := rebase (g j) p) e ⟨p,le_rfl,le_rfl⟩
    intro a w
    have same : spot (g i) ⟨a,w.1⟩ = spot (g j) ⟨a,w.2⟩ := d a w
    exact (profile_eq (g i) ⟨a,w.1⟩).symm.trans
      ((congr m same).trans (profile_eq (g j) ⟨a,w.2⟩))
  obtain ⟨z,f,g'⟩ := t
  exact ⟨z,f.trans (rebase_le l),g'.trans (rebase_le k),f.first⟩

end Singular.Signal.Adapt
end
