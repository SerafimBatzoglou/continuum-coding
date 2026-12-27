import SingularLiteralWalk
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

variable {s k d x y L : α} {w u : Diagram.O}

variable {m z l t : α} {v : Diagram.O}

open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Through)
open Preparation (pathValue)
local notation "Point" => Points 1
variable {B : Bits 1 P} {Z : Obj P} {U V W Y : Point} {b₀ : Bool} {i₀ : Ix K}

open StationaryName (Name)

def cells (Z : Obj P) : Name K P :=
  fun i => ground P (rank i) ∈ᴮ Z

def forBit (c : Fin 3 → α) (L x d y : α) (j : Bool) : Existential α :=
  implies (signed j (.mem d y)) (walk c L x d j)

def output (c : Fin 3 → α) (k L x y : α) : Existential α :=
  .all k ((forBit (some ∘ c) (some L) (some x) none (some y) true).and
    (forBit (some ∘ c) (some L) (some x) none (some y) false))

theorem bit_iff (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hd : g d = ground P (rank i₀)) (j : Bool) :
    (eval g (forBit c L x d y j)).atCond p ↔
      ∀ q ≤ p, (lit (cells (g y) i₀) j).atCond q →
        (pathValue (bits A (g L) a i₀ j)).atCond q := by
  rw [forBit,imp_eq,imp,imp_at,walk_eq A h hx hd,signed_truth,truth,hd]
  rfl

theorem output_iff (A : Listed K limit (book ch) P) (e : Params g c s k)
    (hx : g x = ground P a) :
    (eval g (output c k L x y)).atCond p ↔
      ∀ i j, ∀ q ≤ p, (lit (cells (g y) i) j).atCond q →
        (pathValue (bits A (g L) a i j)).atCond q := by
  rw [output,forces_all (ranks (ρ := K) le_rfl) A.cap e.last]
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

end Singular.Signal.Literal
end
