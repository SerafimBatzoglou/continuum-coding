import SingularAdaptCheckWalk
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt.Check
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

open Address (box edgeM)
open Diagram (Present number)
open Literal (test someIn implies signed entry listed numberTerm fixed totalM together allPairs branch onLevel allNodes after eventual initialM gap nextM emptyM readM witness fit pairing relate row column total chooseBit compareM orderM report points withMap locateM low goes CoversLevels Consistent toThrough node request pairM edgesM walk forBit output verify graph signed_truth member_sign two_imp four_imp guarded le_test natural_test eq_test or_test left_at right_at node_has)

variable {A : Built top book P}
  {c : Fin 3 → α}

variable {s k d x y L : α} {w u : Diagram.O}

variable {m z l t : α} {v : Diagram.O}

open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Through)
open Preparation (pathValue)
local notation "Point" => Points 1
variable {B : Bits 1 P} {Z : Obj P} {U V W Y : Point} {b₀ : Bool} {i₀ : Ix top}

open StationaryName (Name)

def cells (Z : Obj P) : Name top P :=
  fun i => ground P (rank i) ∈ᴮ Z

theorem bit_iff (A : Built top book P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hd : g d = ground P (rank i₀)) (j : Bool) :
    (eval g (forBit c L x d y j)).atCond p ↔
      ∀ q ≤ p, (lit (cells (g y) i₀) j).atCond q →
        (pathValue (bits A (g L) a i₀ j)).atCond q := by
  rw [forBit,imp_eq,imp,imp_at,walk_eq A h hx hd,signed_truth,truth,hd]
  rfl

theorem output_iff (A : Built top book P) (e : Params g c s k)
    (hx : g x = ground P a) :
    (eval g (Literal.output c k L x y)).atCond p ↔
      ∀ i j, ∀ q ≤ p, (lit (cells (g y) i) j).atCond q →
        (pathValue (bits A (g L) a i j)).atCond q := by
  rw [Literal.output,forces_all (ranks (ρ := top) le_rfl) A.bounds.cap e.last]
  apply forall_congr'
  intro i
  have z := bit_iff (L := some L) (x := some x) (y := some y) (d := none) A
    (addLevels e.correct (ground P (rank i))) (a := a) (i₀ := i) (p := p) hx rfl
  rw [and_eq,inf_at]
  constructor
  · rintro ⟨u,v⟩ (_|_)
    · exact (z false).mp v
    exact (z true).mp u
  intro t
  exact ⟨(z true).mpr (t true),(z false).mpr (t false)⟩

end Singular.Signal.Adapt.Check
end
