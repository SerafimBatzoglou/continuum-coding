import SingularAddressTest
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

def cast (i : Place) : Points 1 := Arrays.index i

def doubleAt {ρ : Cardinal.{0}} (h : ℵ₀ ≤ ρ) (i j : Ix ρ) :=
  let C := Packing.coord h
  (C.pair C).rank (i,j)

def threeAt {ρ : Cardinal.{0}} (h : ℵ₀ ≤ ρ) (i j : Ix ρ) (b : Bool) :=
  let C := Packing.coord h
  (C.pair (C.pair C)).rank (i,j,Packing.bit h b)

theorem id_lift {ρ : Cardinal.{0}} (h : ρ ≤ ρ) (x : Ix ρ) : Packing.lift h x = x :=
  Continuum.Index.rank_inj (Packing.lift_eq _ _)

theorem twice_lift {ρ : Cardinal.{0}} (e : ρ = base 1) (h : ℵ₀ ≤ ρ) (i j : Ix ρ) :
    Packing.lift e.le (doubleAt h i j) = twice (Packing.lift e.le i) (Packing.lift e.le j) := by
  subst ρ
  rw [id_lift,id_lift,id_lift]
  rfl

theorem triple_lift {ρ : Cardinal.{0}} (e : ρ = base 1) (h : ℵ₀ ≤ ρ) (i j : Ix ρ) (b : Bool) :
    Packing.lift e.le (threeAt h i j b) =
      FiniteHeight.Tower.triple 1 (Packing.lift e.le i,Packing.lift e.le j,b) := by
  subst ρ
  rw [id_lift,id_lift,id_lift]
  rfl

theorem cast_double (i j : Place) :
    cast (Prescription.pairAt (i,j)) = twice (cast i) (cast j) :=
  twice_lift Grove.one_eq (height_reg 0).unct.le i j

theorem cast_three (i j : Place) (b : Bool) :
    cast (Batch.triple 0 (i,j,b)) = FiniteHeight.Tower.triple 1 (cast i,cast j,b) :=
  triple_lift Grove.one_eq (height_reg 0).unct.le i j b

end Singular.Signal.Address
end
