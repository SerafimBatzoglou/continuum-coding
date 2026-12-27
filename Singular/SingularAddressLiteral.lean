import SingularAddressPlace
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Address
open Continuum Cardinal Value Set SmallName Internal Language
open FiniteHeight (base Points Context mono)
open FiniteHeight.Tower FiniteHeight.Tower.Syntax FiniteHeight.Values
open Continuum.Index (rank)
local notation "Ix" => Continuum.Index
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {g : α → Obj P}
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

open Preparation Preparation.Batch
open Prescription (Place)

def On (g : α → Obj P) (e : Expr α) (a : Place) := Has g e (cast a)

variable {u v : Expr α} {x y : Place} {w : α} {k : ℕ} {i : Ix ℵ₁}

theorem height_at (h : g w = ground P (rank i)) : On g (atom w) (Prescription.lift i) := by
  apply variable_has
  rw [at_rank,cast,Arrays.index,Packing.lift_eq,Prescription.lift,Packing.lift_eq]
  exact h

theorem number_at (h : g w = ground P k) : On g (atom w) (Prescription.num k) := by
  apply variable_has
  rw [at_rank,cast,Arrays.index,Packing.lift_eq,h]
  simp [Prescription.num,Packing.nat]

theorem On.pair (e : On g u x) (f : On g v y) :
    On g (pair u v) (Prescription.pairAt (x,y)) := by
  rw [On,cast_double]
  exact Has.pair e f

theorem On.triple (e : On g u x) (f : On g v y) (j : Bool) :
    On g (triple u v j) (Batch.triple 0 (x,y,j)) := by
  rw [On,cast_three]
  exact Has.triple e f j

theorem On.test (e : On g u x) (cap : Collects ℵ₁ P) {c : Fin 3 → α} (m : LevelsAt g c)
    (j : Bool) :
    cert K g (test c (sign u j)) = cert K (Compiled.args P (Arrays.tag x j)) TestFormula.uniform :=
  tested cap m (Has.sign e j)

def edgeM (c : Fin 3 → α) (a b x y : α) (j : Bool) : Existential α :=
  test c (sign (triple (pair (atom a) (atom x)) (pair (atom b) (atom y)) false) j)

def markM (c : Fin 3 → α) (a k : α) (x : Fin 4 → α) (j : Bool) : Existential α :=
  let t := pair (pair (atom (x 0)) (atom (x 1))) (pair (atom (x 2)) (atom (x 3)))
  test c (sign (triple (pair (atom a) (atom k)) t true) j)

theorem edge_value (cap : Collects ℵ₁ P) {c : Fin 3 → α} (m : LevelsAt g c)
    {a b x y : α} {l : Ix ℵ₁} {n : ℕ} (ha : g a = ground P (rank i))
    (hb : g b = ground P (rank l)) (hx : g x = ground P k) (hy : g y = ground P n) (j : Bool) :
    cert K g (edgeM c a b x y j) =
      cert K (Compiled.args P (Prescription.label (.inl (i,l,k,n)) j)) TestFormula.uniform :=
  (((height_at ha).pair (number_at hx)).triple
    ((height_at hb).pair (number_at hy)) false).test cap m j

theorem mark_value (cap : Collects ℵ₁ P) {c : Fin 3 → α} (m : LevelsAt g c)
    {a b : α} {x : Fin 4 → α} {n : Fin 4 → ℕ} (ha : g a = ground P (rank i))
    (hb : g b = ground P k) (hx : ∀ u, g (x u) = ground P (n u)) (j : Bool) :
    cert K g (markM c a b x j) =
      cert K (Compiled.args P (Prescription.label (.inr (i,n,k)) j)) TestFormula.uniform :=
  (((height_at ha).pair (number_at hb)).triple (((number_at (hx 0)).pair
    (number_at (hx 1))).pair ((number_at (hx 2)).pair (number_at (hx 3)))) true).test cap m j

end Singular.Signal.Address
end
