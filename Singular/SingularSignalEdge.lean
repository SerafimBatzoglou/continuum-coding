import SingularSignalMark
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

def edge (M : Matrix I P) (a b : H₁) (u v : ℕ) : Value P :=
  ⨆ x, M x a u ⊓ M x b v

def Branch (π : Projection R P) (M : Matrix I P) (f : Path R) (r : R) :=
  (∀ a, ∀ s ≤ r, ∃ t ≤ s, ∃ u, (f a u).atCond t) ∧
  ∀ a b, a ≤ b → ∀ s ≤ r, ∀ u v, (f a u).atCond s → (f b v).atCond s →
    (edge M a b u v).atCond (π.proj s)

variable {M : Matrix I P} {f : Path R}

theorem through (h : Branch π M f r) : Through π M f r := by
  refine ⟨h.1,?_⟩
  intro a b e s l u v i j
  obtain ⟨p,k,x,m,n⟩ := (some_at ..).mp (h.2 _ _ e s l u v i j) _ le_rfl
  obtain ⟨t,w,z⟩ := π.lift s p k
  exact ⟨t,w,x,Value.down _ z m,Value.down _ z n⟩

def Total (M : Matrix I P) :=
  ∀ p x a, ∃ q ≤ p, ∃ u, (M x a u).atCond q
def Single (M : Matrix I P) :=
  ∀ p x a u v, (M x a u).atCond p → (M x a v).atCond p → u = v

def branchName (π : Projection R P) (M : Matrix I P) (x : I) : Path R :=
  moved π M x

theorem named (π : Projection R P) (t : Total M) (x : I) (r : R) :
    Branch π M (branchName π M x) r := by
  constructor
  · intro a s _
    obtain ⟨p,l,u,v⟩ := t (π.proj s) x a
    obtain ⟨q,k,w⟩ := π.lift s p l
    exact ⟨q,k,u,Value.down (M x a u) w v⟩
  intro a b _ s _ u v i j
  exact (some_at ..).mpr fun p l =>
    ⟨p,le_rfl,x,Value.down (M x a u) l i,Value.down (M x b v) l j⟩

theorem moveTotal (π : Projection R P) (t : Total M) : Total (moved π M) :=
  fun r x a => (named π t x r).1 a r le_rfl

theorem equalPath (t : Total M) (h : Through π M f r) {x : I} (g : Agrees π M f r x) :
    ∀ s ≤ r, ∀ a u, (f a u).atCond s ↔ (M x a u).atCond (π.proj s) := by
  intro s k a u
  constructor
  · intro i
    apply Value.regular
    intro p l
    obtain ⟨q,e,j⟩ := π.lift s p l
    obtain ⟨w,b,v,z⟩ := moveTotal π t q x a
    have eq : u = v := by
      by_contra ne
      exact g _ ((b.trans e).trans k) a ⟨u,v,ne,Value.down _ (b.trans e) i,z⟩
    exact ⟨_,(π.mono b).trans j,eq.symm ▸ (show (M x a v).atCond (π.proj w) from z)⟩
  intro i
  apply Value.regular
  intro p l
  obtain ⟨w,b,v,z⟩ := h.1 a p (l.trans k)
  have eq : v = u := by
    by_contra ne
    exact g _ ((b.trans l).trans k) a ⟨v,u,ne,z,Value.down _ (π.mono (b.trans l)) i⟩
  exact ⟨w,b,eq ▸ z⟩
end Singular.Signal
end
