import SingularSignalPreserve
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

open BooleanTest (lit)
variable {L : (Fin 4 → I) → ℕ → Value P}

namespace Board
variable {p q r : Board L} {x y : I} {a b : H₁}

/-- Equal pasts, allowing arbitrary renumbering of indices outside the
intersection, and exact agreement on its root. -/
theorem compatible (base : Compatible p.base q.base)
    (h : p.d = q.d) (e : p.bits = q.bits)
    (m : p.node '' p.s = q.node '' q.s)
    (same : ∀ i ∈ p.s ∩ q.s, p.node i = q.node i) : Compatible p q := by
  classical
  obtain ⟨z,k,l⟩ := base
  let f (i : I) := if i ∈ p.s then p.node i else q.node i
  have left (i : I) (a : i ∈ p.s) : f i = p.node i := ite_eq_left a
  have right (i : I) (a : i ∈ q.s) : f i = q.node i := by
    by_cases b : i ∈ p.s
    · exact (left i b).trans (same i ⟨b,a⟩)
    exact ite_eq_right b
  have img (i : I) (a : i ∈ p.s ∪ q.s) : f i ∈ p.node '' p.s :=
    a.elim (fun t => ⟨i,t,(left i t).symm⟩)
      (fun t => m.ge (show f i ∈ q.node '' q.s from ⟨i,t,(right i t).symm⟩))
  obtain ⟨r,c,j,g,w,b⟩ := assemble (L := L) z (p.s ∪ q.s) p.d f p.bits
    (p.active.mono subset_union_left) (p.tiny.union q.tiny) p.short p.lower (by
      intro x u y v a d
      obtain ⟨i,k,t⟩ := img x u
      obtain ⟨j,l,m'⟩ := img y v
      rw [← t,← m']
      exact p.trace i k j l a d)
  refine ⟨r,⟨c.le.trans k,subset_union_left.trans j.ge,g.ge,?_,b,?_,?_⟩,
    ⟨c.le.trans l,subset_union_right.trans j.ge,(g.trans h).ge,?_,?_,?_,?_⟩⟩
  · intro x u a d
    exact (w _ (.inl u) a d).trans (congrFun (left _ u) a)
  · intro x u a d
    obtain ⟨i,k,t⟩ := img _ (j.le u)
    exact ⟨i,k,(w _ (j.le u) a d).trans (congrFun t.symm a)⟩
  · exact fun _ a d => (d (g.le a)).elim
  · intro x u a d
    exact (w _ (.inr u) a (h.ge d)).trans (congrFun (right _ u) a)
  · exact fun i d => (b _ (h.ge d)).trans (congrFun e i)
  · intro x u a d
    obtain ⟨i,k,t⟩ := m.le (img _ (j.le u))
    exact ⟨i,k,(w _ (j.le u) a (h.ge d)).trans (congrFun t.symm a)⟩
  · exact fun _ a d => (d ((g.trans h).le a)).elim

end Board
end Singular.Signal
end
