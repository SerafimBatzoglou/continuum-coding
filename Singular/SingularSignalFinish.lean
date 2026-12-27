import SingularSignalLiteral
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

open Preparation.Batch.Dense
open StationaryName (Name)
open SingularProduct (Model AllReg)
open SmallName (cert)
open Language
variable {B : Signal.Addresses → Value P}

/-- A small actual order carrying the complete ordinals, the input test,
the enumeration and its exact tree choices. -/
structure Finish (κ τ : Cardinal.{0}) (G : Arithmetic (base 0) (base 1))
    (U : J → Stem (base 1) → Value P) (pin : Coord κ τ × Bool ↪ J)
    (B : Signal.Addresses → Value P) (R : Type) [Preorder R] [Nonempty R] where
  small : #R ≤ τ
  model : Model R
  regulars : AllReg R
  cap : Collects ℵ₁ R
  prior : Projection R (Prescription.Layer P)
  cc : prior.QuotientCC ℵ₁
  reals : Projection R (Cohen.AddReals (Ix τ))
  tests : ∀ u b,
    cert κ (SmallName.Compiled.args R (Prescription.label u b)) TestFormula.uniform =
      lit (pull (compose prior (Prescription.back P)) (B u)) b
  outputs : Ix τ → Name κ R
  onto : Function.Surjective outputs
  paths : ∀ b i j, pathValue (relation G (pullTrees (compose prior (Prescription.back P))
    U (pin (slot b (some i),j)))) = lit (outputs b i) j

abbrev Family (T : TreesAt G U) (pin : Coord κ τ × Bool ↪ J)
    (B : Signal.Addresses → Value P) (cl : ShortClosed ℵ₁ P) :=
  trees (T.lift_closed ((congrArg (fun θ => ShortClosed θ P) first_eq).mpr cl)
    ((congrArg (Prescription.back P).ClosedOver first_eq).mpr (Prescription.over P)))
    (Prescription.setup B) (Ix τ × ℕ) pin

variable {cl : ShortClosed ℵ₁ P}

def realProjection (F : Plan (Family T pin B cl)) :
    Projection F.Cond (Cohen.AddReals (Ix τ)) where
  proj p := p.val.base.2
  mono _ _ h := h.1.2
  lift p q l := by
    obtain ⟨r,k,d⟩ := F.initial.lift p (p.val.base.1,q) ⟨le_rfl,l⟩
    exact ⟨r,k,d.2⟩

def reduce (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (k : PairKnaster (Order.succ ℵ₁) P) (h : ℵ_ 2 ≤ κ)
    (F : Plan (Family T pin B cl)) {Y : Entries F} (write : Writes F Y)
    [Nonempty F.Cond] {H : Set F.Cond} [Nonempty H] (sm : #H ≤ τ)
    (d : ∀ x, ∃ y ∈ H, y ≤ x) : Finish κ τ G U pin B H := by
  have c := (Prescription.over P).closed cl
  have j := quotient c F
  have z := chain d j
  have g := cc_of_knaster (aleph0_lt_aleph_one.le.trans (Order.le_succ _))
    (Prescription.pair ch k)
  obtain ⟨m,a,t⟩ := safe c g z
  exact ⟨sm,m,a,t,restrict (start F) d,z,restrict (realProjection F) d,
    Prescription.finalKey ch cl k F j d t h,_,entriesDown d write.onto,readBelow write d c⟩

end Stage
end Singular.Signal
end
