import Continuum.RaisedLinks
import Continuum.NamedGraph

/-! # One coherent choice of all the intermediate tables in the adjusted decoder -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Tower Tower.Syntax Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch (Board Address readValue)
variable {Z : Board (Batch.height i) P} {d : Bool} {b' : Address (Batch.height i) (Batch.height (i+1))}

def encodedTables (y : NodeAt 1 → Value P) : (n : ℕ) → Board (Batch.height (n+1)) P → Value P
  | 0, Z => table Z ⊓ ⨅ u, ⨅ v, ⨅ s, reads (Z u v s) (lit (y (Batch.triple 0 (u,v,s))))
  | n+1, Z => table Z ⊓ ⨆ Y, encodedTables y n Y ⊓ nextTable Y Z

theorem supply_value (cap : CollectsAt (width m) P)
    (h : n+1 ≤ m) {c : Cards C} (s : Levels c v)
    (A : C.Ref a) {T : Γ → Tab (n+1)} (t : Tables.Named (mono h) C T) :
    table (tableTrace t v) ⊓
      cert (width m) v (Tower.Syntax.supply n h c A t).formula =
    encodedTables ((Coordinates.ord P (Batch.height 1).ord).trace (v A.slot)) n (tableTrace t v) := by
  induction n generalizing Γ with
  | zero =>
    rw [Tower.Syntax.supply,encodedTables]
    exact congrArg (table (tableTrace t v) ⊓ ·)
      (encodes_value cap h (c _ h) A t (s 1 h))
  | succ n ih =>
    let l := Nat.le_of_succ_le h
    let R := Tables.Rep (mono l)
    let U := Tables.Named.fresh C (mono l)
    let y := (Coordinates.ord P (Batch.height 1).ord).trace (v A.slot)
    rw [Tower.Syntax.supply,encodedTables]
    apply congrArg (_ ⊓ ·)
    apply some_table l (mono l) (c _ l) _ (s _ l) (fun Z =>
      encodedTables y n Z ⊓ nextTable Z (tableTrace t v))
    intro X Y
    let w := add (add v X.val) Y.val
    have e := s.extend R X.val Y.val
    have b := ih l e (A.extend R) U
    have d := step_value cap h e U (t.extend R)
    have z : tableTrace U w = pairCells (n+1) X.val Y.val := fresh_table _ _ _ _ _
    rw [Context.Code.and,cert_and _ (infinite m),← inf_assoc]
    rw [← z]
    exact congrArg₂ (· ⊓ ·) b d

end Continuum.FiniteHeight.Raised
end
