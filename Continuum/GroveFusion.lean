import Continuum.GroveLower
import Continuum.GroveProjection

/-! # Fusion of projected tree conditions and preservation below the tree height -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

namespace Stage
variable {a c : Stage P θ ρ I} {S : Set (Stage P θ ρ I)} {b : I}

def ranked (P : Type) [Preorder P] (θ ρ : Cardinal.{0}) (I : Type) :
    Ranked (Stage P θ ρ I) P ρ where
  toProjection := prior P θ ρ I
  rank := height
  mono_rank u := u.height

theorem fuses {τ : Cardinal.{0}} (s : Resources P θ ρ) (inf : ℵ₀ ≤ τ) (succ : ρ = Order.succ τ)
    (coll : CollectsAt τ P) : (ranked P θ ρ I).Fuses τ := by
  have reg : RegularHeight ρ := by
    subst ρ
    exact ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  refine ⟨inf,succ,coll,?_⟩
  intro U coh sz a m p _
  have u : Coherent U := fun x v y w z q d k =>
    coh x v y w z (y.move q k) (y.move_le q k) d
  obtain ⟨c,e,g⟩ := u.lower s reg sz p
  refine ⟨c,e.le,?_⟩
  intro x v _
  obtain ⟨t,f⟩ := g x v
  refine ⟨t,fun y d k => ?_⟩
  have l : y ≤ c.move y.first d.first := ⟨le_rfl,d.height,d.supp,d.same⟩
  exact l.trans (f _ k d.first)

variable {n m : ℕ}
local notation "trees" => Stage P (Batch.height m) (Batch.height (m+1)) I

theorem adjusted_fusion (it : Iterated n P) (l : m ≤ n) :
    (ranked P (Batch.height m) (Batch.height (m+1)) I).Fuses (width m) :=
  fuses (adjusted it l) (infinite m) rfl (it.collect m)

theorem points (it : Iterated (m+2) P) (j : ℕ) (l : j ≤ m+1) :
    ClosurePoints (Batch.height (j+1)) trees := by
  rcases l.eq_or_lt with rfl|lt
  · exact upper_points it (by omega)
  exact (adjusted_fusion it (show m ≤ m+2 by omega)).points
    (Order.succ_le_succ (increasing.monotone (Nat.le_of_lt_succ lt))) (it.points j)

theorem levels (it : Iterated (m+2) P) : AdjustedLevels trees (m+1) :=
  it.retain (Nat.lt_succ_self _) (fun j l =>
    points_preserve (height_reg j) (points it j l.le)) (quotient it (by omega))

end Stage
end Continuum.Preparation.Batch.Grove
end
