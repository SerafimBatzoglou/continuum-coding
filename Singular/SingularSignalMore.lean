import SingularSignalBoard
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

/-- Normalization keeps the size estimate independent of the unspecified data. -/
theorem assemble (z : P) (s : Set I) (d : Set H₁)
    (m : I → H₁ → ℕ) (t : H₁ → Row)
    (ne : s.Nonempty) (tiny : s.Countable) (sh : d.Countable) (low : IsLowerSet d)
    (tr : ∀ x ∈ s, ∀ y ∈ s, ∀ b ∈ d, m x b = m y b →
      ∀ a ≤ b, m x a = m y a) :
    ∃ q : Board L, q.base = z ∧ q.s = s ∧ q.d = d ∧
      (∀ x ∈ s, ∀ a ∈ d, q.node x a = m x a) ∧ ∀ a ∈ d, q.bits a = t a := by
  classical
  let q : Board L := {
    base := z
    s := s
    d := d
    node := fun x a => if x ∈ s ∧ a ∈ d then m x a else 0
    bits := fun a => if a ∈ d then t a else fun _ _ => false
    active := ne
    tiny := tiny
    short := sh
    lower := low
    empty := by
      intro x a h
      exact ite_eq_right fun ⟨u,v⟩ => h.elim (fun e => e u) (fun e => e v)
    off := fun _ e => ite_eq_right e
    trace := by
      intro x u y v b h e a l
      rw [ite_eq_left ⟨u,h⟩,ite_eq_left ⟨v,h⟩] at e
      rw [ite_eq_left ⟨u,low l h⟩,ite_eq_left ⟨v,low l h⟩]
      exact tr x u y v b h e a l }
  exact ⟨q,rfl,rfl,rfl,fun _ u _ h => ite_eq_left ⟨u,h⟩,fun _ h => ite_eq_left h⟩

/-- Adding an index may first copy any one old path. Fresh rows will
separate all the current indices. -/
theorem add (p : Board L) {s : Set I} (h : s.Countable) (e : p.s ⊆ s) :
    ∃ q ≤ p, q.s = s ∧ q.d = p.d ∧ q.base = p.base := by
  classical
  obtain ⟨i,m⟩ := p.active
  let f (x : I) := if x ∈ p.s then x else i
  have fn (x : I) : f x ∈ p.s := by unfold f; split <;> assumption
  obtain ⟨q,c,g,j,w,b⟩ := assemble (L := L) p.base s p.d (p.node ∘ f) p.bits
    ⟨i,e m⟩ h p.short p.lower (fun x _ y _ => p.trace _ (fn x) _ (fn y))
  refine ⟨q,⟨c.le,g.symm ▸ e,j.ge,?_,b,?_,?_⟩,g,j,c⟩
  · intro x u a d
    exact (w x (e u) a d).trans (by simp [f,u])
  · intro x u a d
    exact ⟨f x,fn x,w x (g ▸ u) a d⟩
  · exact fun _ d l => (l (j ▸ d)).elim

def ceiling (p : Board L) : H₁ :=
  Classical.choose (SingularProduct.strictBound
    (show RegularHeight ℵ₁ from ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩)
    ((mk_le_aleph0_iff.mpr p.short.to_subtype).trans_lt aleph0_lt_aleph_one)
    (fun a : p.d => a.val))

theorem belowCeiling (h : a ∈ p.d) : a < p.ceiling :=
  Classical.choose_spec (SingularProduct.strictBound
    (show RegularHeight ℵ₁ from ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩)
    ((mk_le_aleph0_iff.mpr p.short.to_subtype).trans_lt aleph0_lt_aleph_one)
    (fun a : p.d => a.val)) ⟨a,h⟩

end Board
end Singular.Signal
end
