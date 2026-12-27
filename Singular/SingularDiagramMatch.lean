import SingularSignalActual
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

namespace Diagram
abbrev O := Ordinal.{0}
variable {a b d x y : O} {s : R}

/-- Arbitrarily varying witnesses may be strengthened separately at each argument. -/
structure MatchAt (a b : O) (M : O → O → R → Prop) (r : R) : Prop where
  down : ∀ {x y t u}, t ≤ r → u ≤ t → M x y t → M x y u
  small : ∀ {x y t}, t ≤ r → M x y t → x < a ∧ y < b
  left : ∀ x < a, ∀ t ≤ r, ∃ u ≤ t, ∃ y, M x y u
  right : ∀ y < b, ∀ t ≤ r, ∃ u ≤ t, ∃ x, M x y u
  compares : ∀ {x y z w t}, t ≤ r → M x y t → M z w t → (x < z ↔ y < w)

variable {M : O → O → R → Prop}

theorem MatchAt.identity (h : MatchAt a b M r) (l : s ≤ r) (e : M x y s) : x = y := by
  induction x using WellFoundedLT.induction generalizing s y with
  | _ x ih =>
    obtain ⟨xa,yb⟩ := h.small l e
    apply le_antisymm
    · by_contra! lt
      obtain ⟨t,g,w,z⟩ := h.left y (lt.trans xa) s l
      have m := (h.compares (g.trans l) z (h.down l g e)).mp lt
      exact m.ne (ih _ lt (g.trans l) z).symm
    · by_contra! lt
      obtain ⟨t,g,w,z⟩ := h.right x (lt.trans yb) s l
      have m := (h.compares (g.trans l) z (h.down l g e)).mpr lt
      exact m.ne (ih _ m (g.trans l) z)

theorem MatchAt.rigid (h : MatchAt a b M r) : a = b := by
  apply le_antisymm
  · by_contra! lt
    obtain ⟨s,l,y,e⟩ := h.left b lt r le_rfl
    exact (h.small l e).2.ne (h.identity l e).symm
  · by_contra! lt
    obtain ⟨s,l,x,e⟩ := h.right a lt r le_rfl
    exact (h.small l e).1.ne (h.identity l e)

end Diagram
end Singular.Signal
end
