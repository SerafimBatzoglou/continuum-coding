import SingularAdaptTest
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

open Address (cast_double cast_three edgeM markM)
open Continuum.Index (rank)
def On (g : α → Obj P) (e : Expr α) (a : Place) := Has g e (cast a)

variable {x y : Place} {w : α} {k : ℕ} {i : Ix ℵ₁}

theorem height_at (h : g w = ground P (rank i)) : On g (atom w) (Prescription.lift i) := by
  apply variable_has
  rw [at_rank,Address.cast,Arrays.index,Packing.lift_eq,Prescription.lift,Packing.lift_eq]
  exact h

theorem number_at (h : g w = ground P k) : On g (atom w) (Prescription.num k) := by
  apply variable_has
  rw [at_rank,Address.cast,Arrays.index,Packing.lift_eq,h]
  simp [Prescription.num,Packing.nat]

theorem On.pair (e : On g u x) (f : On g v y) :
    On g (Address.pair u v) (Prescription.pairAt (x,y)) := by
  rw [On,cast_double]
  exact Has.pair e f

theorem On.triple (e : On g u x) (f : On g v y) (j : Bool) :
    On g (triple u v j) (Batch.triple 0 (x,y,j)) := by
  rw [On,cast_three]
  exact Has.triple e f j

theorem On.test (e : On g u x) (cap : Bounds κ P) {c : Fin 3 → α} (m : LevelsAt g c)
    (j : Bool) :
    cert κ g (Address.test c (sign u j)) = cert κ (Adjusted.Compiled.args P (Arrays.tag x j)) TestFormula.uniform :=
  tested cap m x j (Has.sign e j)

theorem edge_value (cap : Bounds κ P) {c : Fin 3 → α} (m : LevelsAt g c)
    {a b x y : α} {l : Ix ℵ₁} {n : ℕ} (ha : g a = ground P (rank i))
    (hb : g b = ground P (rank l)) (hx : g x = ground P k) (hy : g y = ground P n) (j : Bool) :
    cert κ g (edgeM c a b x y j) =
      cert κ (Adjusted.Compiled.args P (Prescription.label (.inl (i,l,k,n)) j)) TestFormula.uniform :=
  (((height_at ha).pair (number_at hx)).triple
    ((height_at hb).pair (number_at hy)) false).test cap m j

theorem mark_value (cap : Bounds κ P) {c : Fin 3 → α} (m : LevelsAt g c)
    {a b : α} {x : Fin 4 → α} {n : Fin 4 → ℕ} (ha : g a = ground P (rank i))
    (hb : g b = ground P k) (hx : ∀ u, g (x u) = ground P (n u)) (j : Bool) :
    cert κ g (markM c a b x j) =
      cert κ (Adjusted.Compiled.args P (Prescription.label (.inr (i,n,k)) j)) TestFormula.uniform :=
  (((height_at ha).pair (number_at hb)).triple (((number_at (hx 0)).pair
    (number_at (hx 1))).pair ((number_at (hx 2)).pair (number_at (hx 3)))) true).test cap m j


end Singular.Signal.Adapt
end
