import SingularDiagramCompare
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

/-- An ordinal width is either distinguished outright or is the successor
cardinal of a smaller token. The token can always be taken to be initial. -/
theorem width_cases (l : a < (Order.succ K).ord) :
    width a = 0 ∨ width a = (ℵ₀).ord ∨ width a = K.ord ∨
      ∃ y < width a, y = y.card.ord ∧ width a = (Order.succ y.card).ord := by
  have e : a.card ≤ K := Order.lt_succ_iff.mp (lt_ord.mp l)
  have sufficient (c : Cardinal.{0}) (h : a.card = Order.succ c) :
      ∃ y < width a, y = y.card.ord ∧ width a = (Order.succ y.card).ord := by
    refine ⟨c.ord,ord_lt_ord.mpr ((Order.lt_succ c).trans_eq h.symm),?_,?_⟩
    · rw [card_ord]
    · rw [width,card_ord,h]
  rcases e.eq_or_lt with h|h
  · exact .inr (.inr (.inl (congrArg Cardinal.ord h)))
  rcases lt_or_ge a.card ℵ₀ with k|k
  · obtain ⟨n,m⟩ := lt_aleph0.mp k
    cases n with
    | zero => exact .inl (by simp [width,m])
    | succ i =>
      refine .inr (.inr (.inr (sufficient i ?_)))
      rw [succ_eq_of_lt_aleph0 (natCast_lt_aleph0 (n := i)),m,Nat.cast_succ]
  obtain ⟨δ,g⟩ := mem_range_aleph_iff.mpr k
  have t := aleph_lt_aleph.mp (g.trans_lt h)
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp t
  cases n with
  | zero =>
    rw [Nat.cast_zero,aleph_zero] at g
    exact .inr (.inl (congrArg Cardinal.ord g.symm))
  | succ n =>
    refine .inr (.inr (.inr (sufficient (ℵ_ n) ?_)))
    rw [succ_aleph,← Nat.cast_succ,g]

def Next (y d : O) := y = y.card.ord ∧ d = d.card.ord ∧ y < d ∧
  ∀ z : O, z = z.card.ord → z < d → z ≤ y

theorem next_iff (h : y = y.card.ord) : Next y d ↔ d = (Order.succ y.card).ord := by
  constructor
  · rintro ⟨_,k,t,e⟩
    have g := ord_lt_ord.mp (h.symm.trans_lt (t.trans_eq k))
    refine le_antisymm (le_of_not_gt ?_) ((ord_le_ord.mpr (Order.succ_le_iff.mpr g)).trans_eq k.symm)
    intro m
    exact (h.trans_lt (ord_lt_ord.mpr (Order.lt_succ _))).not_ge (e _ (by rw [card_ord]) m)
  · intro k
    refine ⟨h,by rw [k,card_ord],h.trans_lt ((ord_lt_ord.mpr (Order.lt_succ _)).trans_eq k.symm),?_⟩
    intro z w e
    exact w.trans_le ((ord_le_ord.mpr
      (Order.lt_succ_iff.mp (ord_lt_ord.mp (w.symm.trans_lt (e.trans_eq k))))).trans_eq h.symm)

end Diagram
end Singular.Signal
end
