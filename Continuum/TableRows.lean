import Continuum.TableLimits
import Continuum.KnasterProjection

/-! # Uniform amalgamation for the table with varying prescribed bits -/

noncomputable section
namespace Continuum.Table
open Cardinal Set Value BooleanTest
variable {ρ κ μ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {d : Address ρ → Value P} {a b : Address ρ → Bool}

namespace Step
theorem aligned (reg : RegularHeight ρ) {u v : Step d}
    (len : u.tab.height = v.tab.height) (ink : u.tab.ink = v.tab.ink)
    (same : ∀ i ∈ u.tab.support ∩ v.tab.support, u.tab.visits i = v.tab.visits i) :
    (prior d).JoinOver u v := by
  intro x l k
  obtain ⟨w,a,b⟩ := Cond.amalgamate reg
    (show Cond (colour d x) from (u.move x l).tab)
    (show Cond (colour d x) from (v.move x k).tab) len ink same
  exact ⟨trim x w,trim_le l a,trim_le k b,le_rfl⟩

theorem over_knaster (reg : RegularHeight ρ) (few : ∀ X : Type, Delta.FewRoots ρ X) :
    (prior d).OverKnaster (Order.succ ρ) := by
  intro I f big
  obtain ⟨S,s,a⟩ := Cond.common_rows reg few (fun i => colour d (f i).first)
    (fun i => (f i).tab) (Order.succ_le_iff.mp big)
  refine ⟨S,Order.succ_le_iff.mpr s,?_⟩
  intro i hi j hj
  obtain ⟨l,u,v⟩ := a i hi j hj
  exact aligned reg l u v

theorem successor_knaster {θ : Cardinal.{0}} (inf : ℵ₀ ≤ θ) (pow : 2 ^ θ = ρ)
    (eq : Order.succ θ = ρ) : (prior d).OverKnaster (Order.succ ρ) := by
  subst eq
  apply over_knaster ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  intro X
  apply Delta.successor_roots inf
  rw [← pow,← power_mul,mul_eq_self inf]
end Step

end Continuum.Table
end
