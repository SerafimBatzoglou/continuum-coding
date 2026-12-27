import SingularAdaptSplit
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

open Board (Almost Few Track Pattern times few)
variable {X : Type}

theorem almostBound (h : ℵ₁ ≤ τ) (z : X) (cap : τ ^ ℵ₀ ≤ τ)
    (sz : #X ≤ τ) : #(Almost z) ≤ τ := by
  let f (t : Almost z) : Few (H₁ × X) :=
    ⟨(fun i => (i,t.val i)) '' {a | t.val a ≠ z},t.property.image _⟩
  have eq {t u : Almost z} (e : f t = f u) (i : H₁) (k : t.val i ≠ z) :
      t.val i = u.val i := by
    have d : (i,t.val i) ∈ (f u).val := e ▸
      (show (i,t.val i) ∈ (f t).val from ⟨i,k,rfl⟩)
    obtain ⟨j,_,w⟩ := d
    obtain ⟨rfl,m⟩ := Prod.mk.inj w
    exact m.symm
  have inj : Function.Injective f := by
    intro t u e
    apply Subtype.ext
    funext i
    by_cases h : t.val i = z
    · by_cases k : u.val i = z
      · exact h.trans k.symm
      exact (eq e.symm i k).symm
    exact eq e i h
  exact (mk_le_of_injective inj).trans (few (aleph0_lt_aleph_one.le.trans h) cap
    (times (aleph0_lt_aleph_one.le.trans h) ((mk_ord_toType _).le.trans h) sz))


theorem firstLe : ℵ₁ ≤ width 1 := Arrays.first_card.ge.trans (height_le 1)

theorem expLe (h : ℵ₀ ≤ τ) : ((2 : Cardinal.{0}) ^ τ) ^ ℵ₀ = 2 ^ τ := by
  rw [← power_mul,mul_eq_left h h aleph0_pos.ne']

theorem trackBound (h : width 1 ≤ τ) (cap : τ ^ ℵ₀ ≤ τ) : #Track ≤ τ :=
  almostBound (firstLe.trans h) _ cap (mk_nat.le.trans ((infinite 1).trans h))

theorem patternBound (h : width 1 ≤ τ) (cap : τ ^ ℵ₀ ≤ τ) : #Pattern ≤ τ := by
  have a := firstLe.trans h
  have b := (infinite 1).trans h
  have u : #Row ≤ τ := by
    unfold Row
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_arrow,Cardinal.lift_id,Cardinal.lift_id,
      mk_nat,show #Bool = 2 by simp]
    exact ((power_le_power_right h).trans
      (power_le_power_left (aleph0_pos.trans_le b).ne' mk_le_aleph0)).trans cap
  exact times b (few b cap ((mk_ord_toType _).le.trans a))
    (times b (almostBound a _ cap u) (few b cap (trackBound h cap)))

end Singular.Signal.Adapt
end
