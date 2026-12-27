import SingularAdaptConstruct
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt Combined FinitePart extension_refl)
open Iteration.ListName (prod cohen)
open Iteration.Blocks (Coord Entries full slot)
open StationaryName (Name)
open Prescription (Layer setup back)

variable {L : Signal.Data I (Source κ (Slots κ))}

open SmallName SmallName.Internal Language
open Iteration.Final (Same)
open Singular.Wide.Param (Plateau)
open Stage (TrueHeight)
variable [Nonempty R]

theorem Built.trueHeight (F : Built κ L R) : TrueHeight κ R :=
  let h := F.bounds.enough
  let i := (infinite 2).trans h
  fun x _ => ⟨cover_of_domain i x,domain_at i (F.bounds.collect _ h le_rfl) x⟩

theorem Built.powers (F : Built κ L R) : Plateau κ R := by
  have h : Enumerates R κ (Order.succ κ) := ⟨F.outputs,F.onto⟩
  obtain ⟨f,d⟩ := Stage.separated F.reals
  exact fun _ lo hi => ⟨compare_upper (h.smaller hi),lower_of_reals lo f d⟩

def Correct (κ : Cardinal.{0}) (R : Type) [Preorder R] [Nonempty R] :=
  (⊥ : Value R) < ⊤ ∧ Fol.all_forced_in ⊤ (_root_.V (Value R)) ZFC ∧
    Preserved R ℵ₁ ∧ Preserved R (Order.succ κ) ∧ TrueHeight κ R ∧ Plateau κ R

theorem Built.correct (F : Built κ L R) : Correct κ R := by
  have i := (infinite 2).trans F.bounds.enough
  have c := F.bounds.points κ F.bounds.enough le_rfl
  refine ⟨bot_lt_top,models _,?_,points_preserve
    ⟨isRegular_succ i,i.trans_lt (Order.lt_succ _)⟩ c,F.trueHeight,F.powers⟩
  rw [← Arrays.first_card]
  exact points_preserve (height_reg 0) (F.bounds.low.points 0 (Nat.zero_le _))

theorem actual (h : width 2 ≤ κ)
    (L : Signal.Data (Ix (Order.succ κ)) (Origin κ)) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
      Nonempty (Built κ L R) ∧ Correct κ R := by
  have i := (infinite 2).trans h
  have := Continuum.Index.nonempty (i.trans (Order.le_succ κ))
  obtain ⟨P,o,n,⟨F⟩⟩ := construct h ((mk_ord_toType _).le.trans
    (Order.succ_le_iff.mpr (cantor κ))) L
  exact ⟨P,o,n,⟨F⟩,F.correct⟩

end Singular.Signal.Adapt
end
