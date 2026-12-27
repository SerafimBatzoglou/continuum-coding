import SingularSignalFinish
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

theorem assemble (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (cl : ShortClosed ℵ₁ P)
    (k : PairKnaster (Order.succ ℵ₁) P) (h : ℵ_ 2 ≤ κ) (l : κ < τ)
    (reg : RegularHeight τ) (pow : τ ^ κ = τ) (sm : #P ≤ τ)
    (T : TreesAt G U) (pin : Coord κ τ × Bool ↪ J) (B : Signal.Addresses → Value P) :
    ∃ (R : Type) (_ord : Preorder R) (_ne : Nonempty R), Nonempty (Finish κ τ G U pin B R) := by
  have c := (Prescription.over P).closed cl
  have z := cc_of_knaster (aleph0_lt_aleph_one.le.trans (Order.le_succ _))
    (Prescription.pair ch k)
  have ht := h.trans l.le
  have sz := Prescription.layerSize ch ht sm
  have v := Prescription.vertices ch
  have x : #(Ix τ × ℕ) ≤ τ := prod reg.unct.le (mk_ord_toType _).le (mk_le_aleph0.trans reg.unct.le)
  have t := T.lift_closed ((congrArg (fun θ => ShortClosed θ P) first_eq).mpr cl)
    ((congrArg (Prescription.back P).ClosedOver first_eq).mpr (Prescription.over P))
  obtain ⟨F,Y,w⟩ := schedule c z (Size.aleph12.trans h) l reg pow sz v x t
    (Prescription.setup B) pin
  obtain ⟨H,a,d⟩ := denseOrder ht l.le sz v x F
  obtain ⟨p⟩ := nonempty_of_closed aleph0_lt_aleph_one.le c
  have ne : Nonempty F.Cond := ⟨F.start (⟨p,⊤⟩,⊤)⟩
  obtain ⟨u,e,_⟩ := d (Classical.arbitrary F.Cond)
  have m : Nonempty H := ⟨⟨u,e⟩⟩
  exact ⟨H,inferInstance,m,⟨reduce (cl := cl) (T := T) (B := B) (pin := pin) ch k h F w a d⟩⟩

abbrev Positions (κ τ : Cardinal.{0}) := Coord κ τ × Bool
abbrev Source (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (κ τ : Cardinal.{0}) :=
  Origin ch (Positions κ τ)

abbrev initial (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (κ τ : Cardinal.{0}) :=
  Forest ch (Positions κ τ)

abbrev Listed (κ τ : Cardinal.{0}) (L : Data I (Source ch κ τ)) (R : Type)
    [Preorder R] [Nonempty R] :=
  Finish κ τ (arith ch) (pullTrees (Board.head L) (initial ch κ τ))
    (Function.Embedding.refl (Positions κ τ)) (Signal.key L) R

def see {L : Data I (Source ch κ τ)} [Nonempty R] (F : Listed κ τ L R) :
    Projection R (Board L) := compose F.prior (Prescription.back _)

theorem stage [Nonempty I] (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (h : ℵ_ 2 ≤ κ) (l : κ < τ) (reg : RegularHeight τ) (pow : τ ^ κ = τ)
    (i : #I ≤ τ) (L : Data I (Source ch κ τ)) :
    ∃ (R : Type) (_ord : Preorder R) (_ne : Nonempty R),
      ∃ F : Listed κ τ L R, Exact (see F) := by
  have p := (aleph0_le_aleph _).trans h
  have f := (power_le_power_left (aleph_pos _ |>.trans_le (h.trans l.le)).ne' p).trans_eq pow
  have u : #(Positions κ τ) ≤ τ := prod reg.unct.le (Iteration.Blocks.size reg.unct.le l.le)
    (mk_le_aleph0.trans reg.unct.le)
  have g := Size.aleph12.trans (h.trans l.le)
  have sm : #(Source ch κ τ) ≤ τ := small g f u
  have s := Board.size (L := L) ch g f i sm
  have b : ShortClosed ℵ₁ (Board L) := (Board.over L).closed regular
  have a : PairKnaster (Order.succ ℵ₁) (Board L) := Board.knaster ch many
  obtain ⟨R,o,m,⟨F⟩⟩ := assemble ch b a h l reg pow s (atBoard L)
    (Function.Embedding.refl (Positions κ τ)) (Signal.key L)
  have : Nonempty (Prescription.Layer (Board L)) :=
    nonempty_of_closed aleph0_lt_aleph_one.le ((Prescription.over _).closed b)
  exact ⟨R,o,m,F,exactAfter regular (Prescription.over _) F.cc⟩

end Stage
end Singular.Signal
end
