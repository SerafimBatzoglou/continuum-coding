import SingularPrepareTerm
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


variable {u : Term P ν Δ}

theorem mix {A : Set P} (anti : A.Pairwise Incompatible)
    (v : A → Term P ν Δ) (old : ∀ a, Extends a.val (v a) u) :
    ∃ w ≤ u, ∀ a, Extends a.val w (v a) := by
  let g (t : P) (i : Ix ν) (y : Ix Δ) :=
    u.graph t i y ∨ ∃ a : A, t ≤ a.val ∧ (v a).graph t i y
  have eq (a : A) {t : P} (l : t ≤ a.val) {i y} (h : g t i y) :
      (v a).graph t i y := by
    rcases h with h|⟨b,k,bh⟩
    · exact old a t l i y h
    have e : a = b := Subtype.ext (by_contra fun ne =>
      anti a.property b.property ne ⟨t,l,k⟩)
    exact e.symm ▸ bh
  have cut (p : P) : ∃ q ≤ p, ∃ b : Ix ν, ∀ t ≤ q, ∀ i y, g t i y → i < b := by
    by_cases h : ∃ a : A, Compatible p a.val
    · obtain ⟨a,r,l,k⟩ := h
      obtain ⟨q,j,b,d⟩ := (v a).small r
      exact ⟨q,j.trans l,b,fun t m i y x => d t m i y (eq a (m.trans (j.trans k)) x)⟩
    obtain ⟨q,j,b,d⟩ := u.small p
    refine ⟨q,j,b,?_⟩
    rintro t m i y (x|⟨a,k,_⟩)
    · exact d t m i y x
    exact (h ⟨a,t,m.trans j,k⟩).elim
  refine ⟨⟨g,?_,?_,cut⟩,fun _ _ _ => Or.inl,fun a t k _ _ h => Or.inr ⟨a,k,h⟩⟩
  · rintro q p l i y (h|⟨a,k,m⟩)
    · exact Or.inl (u.down l h)
    exact Or.inr ⟨a,l.trans k,(v a).down l m⟩
  intro t i y z h k
  rcases h with h|⟨a,l,m⟩
  · rcases k with k|⟨a,l,m⟩
    · exact u.single h k
    exact (v a).single (old a t l i y h) m
  exact (v a).single m (eq a l k)

structure Cond (P : Type) [Preorder P] (ν Δ : Cardinal.{0}) where
  base : P
  term : Term P ν Δ

instance : Preorder (Cond P ν Δ) where
  le x y := x.base ≤ y.base ∧ Extends x.base x.term y.term
  le_refl _ := ⟨le_rfl,fun _ _ _ _ => id⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1,a.2.trans a.1 b.2⟩

def proj (P : Type) [Preorder P] (ν Δ : Cardinal.{0}) : Projection (Cond P ν Δ) P where
  proj := Cond.base
  mono := fun _ _ k => k.1
  lift x q k := ⟨⟨q,x.term⟩,⟨k,fun _ _ _ _ => id⟩,le_rfl⟩

theorem covers (i : ℵ₀ ≤ ν) : Function.Surjective (proj P ν Δ).proj :=
  fun p => ⟨⟨p,Term.blank i⟩,rfl⟩

theorem stronger {v : Term P ν Δ} (l : q ≤ p) (k : v ≤ u) :
    (⟨q,v⟩ : Cond P ν Δ) ≤ ⟨p,u⟩ := ⟨l,fun t _ i y => k t i y⟩

end Singular.Wide.Prepare
end
