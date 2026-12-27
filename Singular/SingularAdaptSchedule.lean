import SingularAdaptDensity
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


abbrev BottomAt (κ : Cardinal.{0}) (B : Signal.Addresses → Value P) :=
  Bottom.Base (setup B) (Ix (Order.succ κ) × ℕ)

abbrev Program (κ : Cardinal.{0}) (B : Signal.Addresses → Value P) :=
  Iteration.Trees (BottomAt κ B) (Coord κ (Order.succ κ))

theorem bottomDensity (h : width 2 ≤ κ) (den : DenseSize (2 ^ κ) (Layer P))
    (B : Signal.Addresses → Value P) : DenseSize (2 ^ κ) (BottomAt κ B) := by
  obtain ⟨D,size,dense⟩ := den
  let Y := Cohen (Ix (Order.succ κ) × ℕ) Bool
  let f (x : (D × FinitePart Arrays.Vertices) × Y) : BottomAt κ B := (⟨x.1.1.val,x.1.2⟩,x.2)
  have u := Order.succ_le_iff.mpr (cantor κ)
  have big := ((infinite 2).trans h).trans (cantor κ).le
  have c : #Y ≤ 2 ^ κ := cohen big
    (prod big ((mk_ord_toType _).le.trans u) (mk_le_aleph0.trans big))
    (mk_le_aleph0.trans big)
  have v : #Arrays.Vertices ≤ width 2 :=
    prod (infinite 2) ((mk_ord_toType _).le.trans ((height_le 1).trans priorWidth))
      ((mk_ord_toType _).le.trans (height_le 2))
  have m := (vertex_codes (m := 0) v).trans (h.trans (cantor κ).le)
  refine ⟨range f,mk_range_le.trans (prod big (prod big size m) c),?_⟩
  rintro ⟨⟨p,u⟩,v⟩
  obtain ⟨q,h,d⟩ := dense p
  exact ⟨_,mem_range_self ((⟨q,h⟩,u),v),⟨⟨d,extension_refl _ _⟩,le_rfl⟩⟩

variable {B : Signal.Addresses → Value P} {T : Program κ B}

theorem schedule (a : Bounds κ (Layer P)) (den : DenseSize (2 ^ κ) (Layer P))
    (cc : ∀ D : Plan T, (priorPlan D).QuotientCC ℵ₁) :
    ∃ D : Plan T, ∃ Y : Entries D, Schedule.Recorded D Y := by
  obtain ⟨S,z,d⟩ := bottomDensity a.enough den B
  have inf := (infinite 2).trans a.enough
  have u := Order.succ_le_iff.mpr (cantor κ)
  have r : RegularHeight (Order.succ κ) := ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  have pow : ((2 : Cardinal.{0}) ^ κ) ^ κ = 2 ^ κ := by rw [← power_mul,mul_eq_self inf]
  have sz := Schedule.count (((firstLe.trans priorWidth).trans a.enough).trans (cantor κ).le)
    (cantor κ).le pow z ((Iteration.Blocks.size r.unct.le (Order.le_succ _)).trans u)
  obtain ⟨H⟩ := a.list _ sz
  exact Schedule.schedule inf r le_rfl (Order.lt_succ _) d T
    (H.transfer (Bottom.head (setup B) _))
    (fun D => (a.endStep (cc D)).collect κ a.enough le_rfl)

end Singular.Signal.Adapt
end
