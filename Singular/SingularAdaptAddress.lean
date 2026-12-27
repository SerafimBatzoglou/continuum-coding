import SingularAdaptActual
import Continuum.RaisedKey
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

open Address (Expr variableAt box atom pair triple sign twice cards cast)
open FiniteHeight (base Points Context mono)
open FiniteHeight.Tower FiniteHeight.Tower.Syntax
open FiniteHeight.Values (pointAt at_rank)
open SmallName Internal Language Language.Assembly
open Prescription (Place)
variable [Nonempty P] {α : Type} {g : α → Obj P} {u v : Expr α} {x y : Points 1}

def Has (g : α → Obj P) (t : Expr α) (i : Points 1) :=
  ∀ p, FiniteHeight.Raised.Computes t.term g (pointAt P i) p

theorem space : base 1 ≤ width 2 :=
  Grove.one_eq.ge.trans ((height_le 1).trans priorWidth)

theorem variable_has {a : α} (e : g a = pointAt P x) : Has g (atom a) x := by
  have z : Packed (width 2) (g a) := by
    rw [e,at_rank]
    exact Packed.ground_packed (infinite 2) _
      ((lt_ord.mp (Continuum.Index.rank_lt x)).le.trans space)
  intro p
  rw [← e]
  exact FiniteHeight.Raised.ref_value (variableAt a) z p

theorem Has.pair (a : Has g u x) (b : Has g v y) : Has g (Address.pair u v) (twice x y) := by
  intro p
  let l : 1 ≤ 2+1 := by decide
  exact ((FiniteHeight.Raised.single (C := box α) (g := v.pts) (mono l) (inf 1)
    (space.trans (Order.le_succ _)) (inf 1) (b p)).cons (g := u.pts) (a p)).rank

theorem Has.triple (a : Has g u x) (b : Has g v y) (j : Bool) :
    Has g (triple u v j) (FiniteHeight.Tower.triple 1 (x,y,j)) := by
  intro p
  let l : 1 ≤ 2+1 := by decide
  let t := FiniteHeight.Raised.single (C := box α)
    (g := fun _ => Packing.bit (inf 1) j) (mono l) (inf 1)
    (space.trans (Order.le_succ _)) (inf 1)
    (FiniteHeight.Raised.number_value (C := box α) l (inf 1) g j.toNat p)
  exact ((t.cons (g := v.pts) (b p)).cons (g := u.pts) (a p)).rank

theorem Has.sign (a : Has g u x) (j : Bool) : Has g (sign u j) (tag (x,j)) :=
  fun p => FiniteHeight.Raised.tag_value (C := box α) (show 1 ≤ 2 by decide)
    (x := u.pts) (a p) j

end Singular.Signal.Adapt
end
