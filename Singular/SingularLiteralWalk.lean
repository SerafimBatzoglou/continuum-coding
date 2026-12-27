import SingularLiteralPair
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

def edgesM (c : Fin 3 → α) (L x d m : α) (j : Bool) : Existential α :=
  (.all (c 1)
    (.all (some (c 1))
    (.all (some (some (c 1)))
    (.all (some (some (some (c 1))))
    (pairM (some ∘ (some ∘ (some ∘ (some ∘ c)))) (some (some (some (some L)))) (some (some (some (some x))))
      (some (some (some (some d)))) (some (some (some (some m)))) (some (some (some none))) (some (some none)) (some none) none j)))))

theorem edges_iff (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hd : g d = ground P (rank i₀)) (j : Bool) :
    (eval g (edgesM c L x d m j)).atCond p ↔ Consistent (bits A (g L) a i₀ j) (g m) p := by
  unfold edgesM Consistent
  erw [forces_all run_point A.cap (h 1)]
  apply forall_congr'
  intro u
  erw [forces_all run_point A.cap ((addLevels h _) 1)]
  apply forall_congr'
  intro v
  erw [forces_all run_point A.cap ((addLevels (addLevels h _) _) 1)]
  apply forall_congr'
  intro w
  erw [forces_all run_point A.cap ((addLevels (addLevels (addLevels h _) _) _) 1)]
  apply forall_congr'
  intro y
  exact pair_value (x := (some (some (some (some x))))) (L := (some (some (some (some L)))))
    (d := (some (some (some (some d))))) (m := (some (some (some (some m)))))
    (y := (some (some (some none)))) (z := (some (some none))) (l := (some none)) (t := none)
    A (addLevels (addLevels (addLevels (addLevels h (ground P (rank u))) (ground P (rank v))) (ground P (rank w))) (ground P (rank y))) (a := a) (i₀ := i₀)
    (U := u) (V := v) (W := w) (Y := y) hx hd rfl rfl rfl rfl j

def walk (c : Fin 3 → α) (L x d : α) (j : Bool) : Existential α :=
  .ex ((row none (some (c 1)) (some (c 1))).and
    (edgesM (some ∘ c) (some L) (some x) (some d) none j))

theorem walk_eq (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hd : g d = ground P (rank i₀)) (j : Bool) :
    eval g (walk c L x d j) = pathValue (bits A (g L) a i₀ j) := by
  rw [walk,ex_eq]
  apply path_criterion
  intro m p
  rw [and_eq,inf_at]
  exact and_congr (row_levels A.cap (addLevels h m.val))
    (edges_iff (L := some L) (x := some x) (d := some d) (m := none)
      A (addLevels h m.val) hx hd j)

end Singular.Signal.Literal
end
