import SingularSignalStage
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

namespace Stage
open Preparation Sealing BooleanTest
open FiniteHeight (base Points)
open FiniteHeight.Tower.Syntax (first_eq)
open Iteration.Prescribe (compose)
open Iteration.Blocks (Coord block digit slot)

variable {κ τ : Cardinal.{0}} {J : Type}
    {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

open Iteration (Plan Trees)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Blocks (Entries Writes full)
open Iteration.ListName (prod cohen)
open Preparation.Bottom (Base start trees)
variable {G : Arithmetic (base 0) (base 1)}
variable {V X : Type}
    {U : J → Stem (base 1) → Value P}
    {T : TreesAt G U}
    {pin : Coord κ τ × Bool ↪ J} {A : LabelsAt P V}

theorem finiteSize (v : #V ≤ ℵ_ 2) : #(FinitePart V) ≤ ℵ_ 2 := by
  obtain ⟨e⟩ := (le_def _ _).mp (v.trans_eq (mk_ord_toType _).symm)
  have j : Function.Injective (Q.push (l := fun _ : Set V => ∅)
      (fun _ => ∅) e) := fun x y h => by
    simpa using congrArg (Q.pull (fun _ => ∅) e) h
  let _ : Infinite Kappa := aleph0_le_mk_iff.mp
    ((aleph0_le_aleph 2).trans_eq (mk_ord_toType _).symm)
  exact (mk_le_of_injective j).trans (Q.size.trans_eq (mk_ord_toType _))

theorem baseSize (h : ℵ_ 2 ≤ τ) (sm : #P ≤ τ) (v : #V ≤ ℵ_ 2) (x : #X ≤ τ)
    (A : LabelsAt P V) : #(Base A X) ≤ τ := by
  let f (a : Combined A) := (a.first,a.part)
  have inj : Function.Injective f := by
    rintro ⟨p,b⟩ ⟨q,c⟩ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  have l := (aleph0_le_aleph _).trans h
  exact prod l ((mk_le_of_injective inj).trans (prod l sm ((finiteSize v).trans h)))
    (cohen l x (mk_le_aleph0.trans l))

theorem ccAfter (cl : ShortClosed ℵ₁ P) (cc : ChainCondition (Order.succ ℵ₁) P)
    (b : π.QuotientCC ℵ₁) : ChainCondition (Order.succ ℵ₁) R := by
  have a : RegularHeight ℵ₁ := ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩
  have d : RegularHeight (Order.succ ℵ₁) :=
    ⟨isRegular_succ a.unct.le,a.unct.trans (Order.lt_succ _)⟩
  exact (π.quotient_iff d cc).mp (widen_quotient a d (Order.le_succ _) cl b)

theorem quotient (cl : ShortClosed ℵ₁ P) (D : Plan (trees T A X pin)) :
    (start D).QuotientCC ℵ₁ :=
  (congrArg (start D).QuotientCC first_eq).mp (Bottom.quotient
    ((congrArg (fun ρ => ShortClosed ρ P) first_eq).mpr cl) D)

theorem cap (cl : ShortClosed ℵ₁ P) (cc : ChainCondition (Order.succ ℵ₁) P)
    (l : ℵ₁ ≤ κ) (D : Plan (trees T A X pin)) :
    ∀ t : Set D.Cond, t.Pairwise Incompatible → #t ≤ κ :=
  fun _ h => (Order.lt_succ_iff.mp ((ccAfter cl cc (quotient cl D)).thin h)).trans l

theorem schedule (cl : ShortClosed ℵ₁ P) (cc : ChainCondition (Order.succ ℵ₁) P)
    (l : ℵ₁ ≤ κ) (d : κ < τ) (reg : RegularHeight τ) (pow : τ ^ κ = τ)
    (sm : #P ≤ τ) (v : #V ≤ ℵ_ 2) (x : #X ≤ τ)
    (T : TreesAt G U) (A : LabelsAt P V) (pin : Coord κ τ × Bool ↪ J) :
    ∃ D : Plan (trees T A X pin), ∃ Y : Entries D, Writes D Y :=
  Iteration.Blocks.schedule_bound reg (aleph0_lt_aleph_one.le.trans l) d pow
    (baseSize (Size.succ_one.ge.trans (Order.succ_le_iff.mpr (l.trans_lt d))) sm v x A)
    _ (cap cl cc l)

end Stage
end Singular.Signal
end
