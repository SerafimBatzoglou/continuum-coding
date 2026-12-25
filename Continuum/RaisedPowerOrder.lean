import Continuum.RaisedBooleanGood

/-! # A good order on the entire adjusted power set for the constructed forcing -/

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
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

open Template Template.Boolean

variable {F : Language.Matrix (Params (n+1))}
    {B : NodeAt (n+2) → Name (Batch.height (n+1)) P}
    {a : Fin (n+2) → α} {b : Fin (n+1) → α} {v : α → Obj P}

open Batch (FinalBase Places Rows)
open Iteration (Plan)
open Iteration.Prescribe (LabelsAt)
open Iteration.Blocks (Entries full)

variable {V₀ : Type} {L : LabelsAt P V₀} {t : Rows n P}
    {T : Iteration.Trees (FinalBase n L) (Places n)} {D : Plan T}
    [Nonempty D.Cond] {Y : Entries D}

theorem power_large (D : Plan T) [Nonempty D.Cond] (p : D.Cond) :
    ∃ f : NodeAt (n+2) → Obj D.Cond, (∀ i, (powerDomain (n+1) (f i)).atCond p) ∧
      ∀ i j q, q ≤ p → (f i =ᴮ f j).atCond q → i = j := by
  let e := Packing.nat (Batch.height_infinite (n+1))
  let A i := Function.extend e (Batch.Applies.real D i) (fun _ => ⊥)
  refine ⟨fun i => (write (A i)).val,fun i => write_sub _ _,?_⟩
  intro i j q _ eq
  by_contra ne
  obtain ⟨s,d,k,y,t⟩ := Batch.Applies.distinct D i j ne q
  have a := (Internal.eq_iff ..).mp eq ((points D.Cond (n+1)).point (e k)) s d
  change ((points D.Cond (n+1)).trace ((points D.Cond (n+1)).write (A i)) (e k)).atCond s ↔
    ((points D.Cond (n+1)).trace ((points D.Cond (n+1)).write (A j)) (e k)).atCond s at a
  rw [Coordinates.trace_write,Coordinates.trace_write] at a
  unfold A at a
  rw [e.injective.extend_apply,e.injective.extend_apply] at a
  exact t s le_rfl (a.mp y)

theorem written_power_order (w : Batch.Written t D Y)
    (key : Batch.Arrays.LiteralValues (t.move (Batch.priorPlan D))) (h : 2 ≤ n+1) (p : D.Cond) :
    GoodAt p (powerDomain (n+1)) (powerRow (Tower.Syntax.matrix h)) false
      (Lookup.project (Tower.Syntax.matrix h)) :=
  power_order (realizes w key h) (power_large D p)

end Continuum.FiniteHeight.Raised
end
