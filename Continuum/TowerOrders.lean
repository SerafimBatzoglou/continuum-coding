import Continuum.PointedOutput
import Continuum.TowerPowerOrder

/-! # Both good well-orders on one forcing with the sole parameter K -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : Index m → Obj P → Value P}
    {x y z : Obj P} {i j : Index m}

open Language.Matrix (add)
open Iteration.Final Tower.Full
variable {F : Language.Matrix (Params m)}

variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

variable {κ μ : Cardinal.{0}} {ψ : Existential FiniteHeight.Entry}

open Values (Jech615 Jech32 pointed_decoder)
variable {n : ℕ}

theorem forced_hereditary_order (mc : Jech615) (cb : Jech32)
    (lev : FiniteLevels P) (cap : Collects (base m) P) (sat : forcedAt p (overH m (sentence F))) :
    GoodAt p (smallDomain m) (resolved (powerRow F) (Pointed.formula m)) true (Pointed.rows F) :=
  (pointed_decoder mc cb cap p).good lev cap sat

def BothOrders (p : P) (F : Language.Matrix (Params m)) :=
  GoodAt p (powerDomain m) (powerRow F) false (Lookup.project F) ∧
  GoodAt p (smallDomain m) (resolved (powerRow F) (Pointed.formula m)) true (Pointed.rows F)

theorem sigma_both_orders (mc : Jech615) (cb : Jech32)
    (lev : FiniteLevels P) (cap : Collects (base (n+1)) P)
    (h : 3 ≤ n+2) (sat : forcedAt p (overH (n+1) (Unified.sigma (n+2) h))) :
    BothOrders p (Tower.Syntax.matrix (n := n) (by omega)) :=
  ⟨sigma_power_order lev cap h sat,forced_hereditary_order mc cb lev cap sat⟩

theorem orders_on_tower (mc : Jech615) (cb : Jech32)
    {h : 3 ≤ n+2} (t : Preparation.TowerOutput h P) (p : P) :
    BothOrders p (Tower.Syntax.matrix (n := n) (by omega)) :=
  sigma_both_orders mc cb (finite_uncollapsed t.preserves.cards) t.factors.collects h
    (le_top.trans t.sigma.ge)

theorem force_both_orders (rules : Preparation.Fact3) (club : StationaryName.Jech113aOver)
    (mc : Jech615) (cb : Jech32) (h : 3 ≤ n+2) (a : Preparation.Lower (n+2)) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Preparation.TowerOutput h R ∧
      ∀ p : R, BothOrders p (Tower.Syntax.matrix (n := n) (by omega)) := by
  obtain ⟨R,_,_,t⟩ := Preparation.composed_endpoint rules club h a
  exact ⟨R,_,_,t,orders_on_tower mc cb t⟩

end Continuum.FiniteHeight.Template.Boolean
end
