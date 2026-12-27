import SingularDiagramIndex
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

/-- The relation exposed by a purported witness on d and a. It compares
positions by the label of b and their values in a by membership. -/
structure Present (d a : O) (M : O → O → R → Prop) (r : R) : Prop where
  down : ∀ {x y t u}, t ≤ r → u ≤ t → M x y t → M x y u
  small : ∀ {x y t}, t ≤ r → M x y t → x < d ∧ y < a
  left : ∀ x < d, ∀ t ≤ r, ∃ u ≤ t, ∃ y, M x y u
  right : ∀ y < a, ∀ t ≤ r, ∃ u ≤ t, ∃ x, M x y u

variable {M : O → O → R → Prop}

def Sorts (b : O) (M : O → O → R → Prop) (r : R) :=
  ∀ ⦃x y z w t⦄, t ≤ r → M x y t → M z w t →
    (position b x < position b z ↔ y < w)

theorem sameOrdinal (dEq : d = width b) (h : Present d a M r) (e : Sorts b M r) :
    b = a := by
  subst d
  let N (x y : O) (s : R) := ∃ z, M z y s ∧ position b z = x
  apply MatchAt.rigid (M := N) (r := r)
  constructor
  · rintro x y t u l k ⟨z,j,rfl⟩
    exact ⟨z,h.down l k j,rfl⟩
  · rintro x y t l ⟨z,j,rfl⟩
    exact ⟨earlier (h.small l j).1,(h.small l j).2⟩
  · intro x q t l
    obtain ⟨z,k,rfl⟩ := fills q
    obtain ⟨u,m,y,j⟩ := h.left z k t l
    exact ⟨u,m,y,z,j,rfl⟩
  · intro y q t l
    obtain ⟨u,m,z,j⟩ := h.right y q t l
    exact ⟨u,m,_,z,j,rfl⟩
  · rintro x y z w t l ⟨i,f,rfl⟩ ⟨j,g,rfl⟩
    exact e l f g

def mapping (a : O) (x y : O) (_ : R) := x < width a ∧ position a x = y

theorem unmixed (a : O) (r : R) :
    Present (width a) a (mapping a) r ∧ Sorts a (mapping a) r := by
  refine ⟨⟨fun _ _ e => e,?_,?_,?_⟩,?_⟩
  · rintro x y t _ ⟨l,rfl⟩
    exact ⟨l,earlier l⟩
  · exact fun x l t _ => ⟨t,le_rfl,_,l,rfl⟩
  · intro y l t _
    obtain ⟨z,k,rfl⟩ := fills l
    exact ⟨t,le_rfl,z,k,rfl⟩
  · rintro x y z w t _ ⟨_,rfl⟩ ⟨_,rfl⟩
    exact Iff.rfl

end Diagram
end Singular.Signal
end
