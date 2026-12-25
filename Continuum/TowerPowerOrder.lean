import Continuum.BooleanGood
import Continuum.ComposedEndpoint

/-! # The good power-set well-order with the single parameter K on the tower -/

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

open ListAt
variable {A : Obj P}
variable {H : Obj P → Value P}

variable {n : ℕ}

theorem sigma_power_order (lev : FiniteLevels P) (cap : Collects (base (n+1)) P)
    (h : 3 ≤ n+2) (sat : forcedAt p (overH (n+1) (Unified.sigma (n+2) h))) :
    let F := Tower.Syntax.matrix (n := n) (by omega)
    GoodAt p (powerDomain (n+1)) (powerRow F) false (Lookup.project F) :=
  forced_power_order lev cap sat

theorem power_order_on_tower {h : 3 ≤ n+2} (t : Preparation.TowerOutput h P) (p : P) :
    let F := Tower.Syntax.matrix (n := n) (by omega)
    GoodAt p (powerDomain (n+1)) (powerRow F) false (Lookup.project F) :=
  sigma_power_order (finite_uncollapsed t.preserves.cards) t.factors.collects h
    (le_top.trans t.sigma.ge)

theorem force_power_order (rules : Preparation.Fact3) (club : StationaryName.Jech113aOver)
    (h : 3 ≤ n+2) (a : Preparation.Lower (n+2)) :
    let F := Tower.Syntax.matrix (n := n) (by omega)
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Preparation.TowerOutput h R ∧
      ∀ p : R, GoodAt p (powerDomain (n+1)) (powerRow F) false (Lookup.project F) := by
  obtain ⟨R,_,_,t⟩ := Preparation.composed_endpoint rules club h a
  exact ⟨R,_,_,t,power_order_on_tower t⟩

end Continuum.FiniteHeight.Template.Boolean
end
