import SingularAdaptBase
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

def side (π : Projection R P) (S : Type) [Preorder S] : Projection (R × S) (P × S) where
  proj x := (π.proj x.1,x.2)
  mono _ _ h := ⟨π.mono h.1,h.2⟩
  lift p q h := by
    obtain ⟨z,d,t⟩ := π.lift p.1 q.1 h.1
    exact ⟨(z,q.2),⟨d,h.2⟩,t,le_rfl⟩

theorem sideThin (h : ThinDense π ρ) (S : Type) [Preorder S] : ThinDense (side π S) ρ := by
  obtain ⟨G,a,k⟩ := h
  refine ⟨{x | x.1 ∈ G},?_,?_⟩
  · intro x
    obtain ⟨z,m,d⟩ := a x.1
    exact ⟨(z,x.2),m,d,le_rfl⟩
  intro I f g t
  obtain ⟨U,b,j⟩ := k (fun i => (f i).1) g t
  refine ⟨U,b,?_⟩
  intro i m l n p w v
  obtain ⟨r,d,e,u⟩ := j i m l n p.1 w.1 v.1
  exact ⟨(r,p.2),⟨d,w.2⟩,⟨e,v.2⟩,u,le_rfl⟩

def under (κ : Cardinal.{0}) (J : Type) : Projection (Source κ J) (Base κ) :=
  side (side (Grove.Stage.prior _ _ _ _) _) _

def trees (κ : Cardinal.{0}) (J : Type) : Projection (Source κ J) (Forest J) :=
  compose (Projection.left _ _) (Projection.left _ _)

theorem sourceThin : ThinDense (under κ J) (height 2) :=
  sideThin (sideThin (treeThin (height_le 1) (expLe (infinite 0)).le) _) _

theorem overTrees (h : width 1 ≤ κ) : (trees κ J).ClosedOver ℵ₁ := by
  have f := Order.succ_le_succ ((infinite 1).trans h)
  rw [succ_aleph0] at f
  have g := Order.succ_le_succ (infinite 1)
  rw [succ_aleph0] at g
  exact Projection.ClosedOver.comp (Projection.left_closed _ (shorter g (Adjust.closed (infinite 1))))
    (Projection.left_closed _ (shorter f (Adjust.closed ((infinite 1).trans h)))) (fun _ => rfl)

theorem sourceClosed (h : width 1 ≤ κ) : ShortClosed ℵ₁ (Source κ J) :=
  (overTrees h).closed forestClosed

theorem baseClosed (h : width 1 ≤ κ) : ShortClosed ℵ₁ (Base κ) := by
  have f := Order.succ_le_succ ((infinite 1).trans h)
  rw [succ_aleph0] at f
  have g := Order.succ_le_succ (infinite 1)
  rw [succ_aleph0] at g
  exact productClosed (productClosed startClosed (shorter g (Adjust.closed (infinite 1))))
    (shorter f (Adjust.closed ((infinite 1).trans h)))

end Singular.Signal.Adapt
end
