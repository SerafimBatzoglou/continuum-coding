import SingularLiteralEntry
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Literal
open Continuum Cardinal Value Set SmallName Internal Language
open Language.Matrix (add)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd rank_inj)
open BooleanTest (lit)
local notation "Ix" => Continuum.Index
local notation "H₁" => Continuum.Index ℵ₁
local notation "Mat" => Language.Matrix
variable {P : Type} [Preorder P] [Nonempty P] {α β : Type} {I : Type*} {g : α → Obj P}
    {p q : P} {a b : Ordinal.{0}} {i j : α}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Diagram Stage Address
variable {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁} {A : Listed K limit (book ch) P}
  {c : Fin 3 → α}

def numberTerm (α : Type) (n : ℕ) : Expr α :=
  ⟨fun _ => Packing.nat (FiniteHeight.Tower.inf 1) n,
    FiniteHeight.Tower.Syntax.number (show 1 ≤ 2+1 by decide) n⟩

theorem number_ok (g : α → Obj P) (n : ℕ) : On g (numberTerm α n) (Prescription.num n) := by
  have eq : Address.cast (Prescription.num n) = Packing.nat (FiniteHeight.Tower.inf 1) n := by
    apply rank_inj
    rw [Address.cast,Preparation.Batch.Arrays.index,Packing.lift_eq]
    simp [Prescription.num,Packing.nat]
  rw [On,eq]
  exact fun p => FiniteHeight.Values.number_value (C := box α)
    (show 1 ≤ 2+1 by decide) g n p

def fixed (c : Fin 3 → α) (a : α) (k : ℕ) (x : Fin 4 → α) (j : Bool) : Existential α :=
  let t := Address.pair (Address.pair (atom (x 0)) (atom (x 1)))
    (Address.pair (atom (x 2)) (atom (x 3)))
  Address.test c (sign (Address.triple
    (Address.pair (atom a) (numberTerm α k)) t true) j)

theorem fixed_value (A : Listed K limit (book ch) P) (m : LevelsAt g c)
    {a : α} {l : H₁} {x : Fin 4 → α} {n : Fin 4 → ℕ} (ha : g a = ground P (rank l))
    (k : ℕ) (hx : ∀ u, g (x u) = ground P (n u)) (j : Bool) :
    eval g (fixed c a k x j) =
      lit (BooleanTest.pull (see A) (Board.mark (book ch) l n k)) j := by
  refine Eq.trans ?_ (A.tests (.inr (l,n,k)) j)
  exact (((height_at ha).pair (number_ok g k)).triple (((number_at (hx 0)).pair
    (number_at (hx 1))).pair ((number_at (hx 2)).pair (number_at (hx 3)))) true).test A.cap m j

theorem edge_eq (A : Listed K limit (book ch) P) (m : LevelsAt g c)
    {a b x y : α} {u l : H₁} {k n : ℕ} (ha : g a = ground P (rank u))
    (hb : g b = ground P (rank l)) (hx : g x = ground P k) (hy : g y = ground P n) :
    eval g (edgeM c a b x y true) =
      BooleanTest.pull (see A) (edge (Board.names (book ch)) u l k n) :=
  (edge_value A.cap m ha hb hx hy true).trans (A.tests (.inl (u,l,k,n)) true)

end Singular.Signal.Literal
end
