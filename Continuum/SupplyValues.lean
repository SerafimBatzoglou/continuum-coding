import Continuum.TableLinks

/-! # The same nested partial tables for all requests -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Values
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Tower Tower.Syntax Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}

open StationaryName

theorem supply_value (cl : AllPoints P) (cap : Collects (base m) P)
    (h : n+1 ≤ m) {c : Cards C} (s : Levels c v)
    (A : C.Ref a) {T : Γ → Tab (n+1)} (t : Tables.Named (mono h) C T) :
    Tower.Full.table (tableTrace t v) ⊓
      cert (base m) v (Tower.Syntax.supply n h c A t).formula =
    Tower.Full.tables ((Tower.Full.points P 1).trace (v A.slot)) n (tableTrace t v) := by
  induction n generalizing Γ with
  | zero =>
    rw [Tower.Syntax.supply,Tower.Full.tables]
    exact congrArg (Tower.Full.table (tableTrace t v) ⊓ ·)
      (encodes_value cap h (c _ h) A t (s 1 h))
  | succ n ih =>
    let l := Nat.le_of_succ_le h
    let R := Tables.Rep (mono l)
    let U := Tables.Named.fresh C (mono l)
    let y := (Tower.Full.points P 1).trace (v A.slot)
    rw [Tower.Syntax.supply,Tower.Full.tables,Tower.Full.allCells,Coordinates.ternary_eq]
    apply congrArg (_ ⊓ ·)
    apply some_table (mono l) (c _ l) _ (s _ l) (fun Z =>
      Tower.Full.tables y n Z ⊓ Tower.Full.link Z (tableTrace t v))
    intro X Y
    let w := add (add v X.val) Y.val
    have e := s.extend R X.val Y.val
    have b := ih l e (A.extend R) U
    have d := step_value cl cap (Tower.regular n) h e U (t.extend R)
    have z : tableTrace U w = pairCells (n+1) X.val Y.val := fresh_table _ _ _ _ _
    rw [Context.Code.and,cert_and _ (Tower.inf m),← inf_assoc]
    rw [← z]
    exact congrArg₂ (· ⊓ ·) b d

end Continuum.FiniteHeight.Values
end
