import SingularDiagramMatch
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

namespace Diagram

variable {a b d x y : O} {s : R}

def index (a : O) : a.ToType ≃ Iio a := Ordinal.ToType.mk.symm.toEquiv

def width (a : O) : O := a.card.ord

def arrange (a : O) : Iio (width a) ≃ Iio a :=
  (index (width a)).symm.trans ((Classical.choice (Cardinal.eq.mp
    ((mk_ord_toType a.card).trans (mk_toType a).symm))).trans (index a))

open Classical in
def position (a x : O) : O := if h : x < width a then (arrange a ⟨x,h⟩).val else 0

theorem earlier (l : x < width a) : position a x < a := by
  rw [position,dite_eq_left l]
  exact (arrange a ⟨x,l⟩).property

theorem fills (l : x < a) : ∃ y < width a, position a y = x := by
  obtain ⟨⟨y,h⟩,e⟩ := (arrange a).surjective ⟨x,l⟩
  change y < width a at h
  exact ⟨y,h,by rw [position,dite_eq_left h,e]⟩

theorem faithful (l : x < width a) (m : y < width a) (e : position a x = position a y) :
    x = y := by
  rw [position,dite_eq_left l,position,dite_eq_left m] at e
  exact congrArg Subtype.val ((arrange a).injective (Subtype.ext e))

theorem width_le (a : O) : width a ≤ a := Cardinal.ord_card_le a

theorem width_small (l : a < (Order.succ ρ).ord) : width a ≤ ρ.ord :=
  ord_le_ord.mpr (Order.lt_succ_iff.mp (lt_ord.mp l))

def tag (a y : O) := a.card = Order.succ y.card

end Diagram
end Singular.Signal
end
