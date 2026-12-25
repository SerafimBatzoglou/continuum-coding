import Continuum.DescentOrder
import Continuum.QuotientBounds

/-! # Projecting branch decisions to the earlier order when no split is possible -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

namespace BranchLift

abbrev lifted (π : Projection R P) (D : FiniteHeight.Tower.Eval.Bits i P) :
    FiniteHeight.Tower.Eval.Bits i R := fun k u v => pull π (D k u v)

variable {D : FiniteHeight.Tower.Eval.Bits i P} {r : R}

def up (π : Projection R P) (b : Through D p) (le : π.proj r ≤ p) : Through (lifted π D) r where
  D j v x := x ≤ r ∧ ∃ p, π.proj x ≤ p ∧ b.D j v p
  below h := h.1
  dense j x l := by
    obtain ⟨p,k,v,m⟩ := b.dense j _ ((π.mono l).trans le)
    obtain ⟨y,e,f⟩ := π.lift _ _ k
    exact ⟨y,e,v,e.trans l,p,f,m⟩
  level := by
    rintro j v _ ⟨_,p,l,m⟩
    exact Value.down (D 2 v j) l (b.level m)
  unique := by
    rintro _ _ _ _ _ ⟨_,p,l,m⟩ ⟨_,q,k,n⟩ ⟨z,u,v⟩
    exact b.unique m n ⟨_,(π.mono u).trans l,(π.mono v).trans k⟩
  coherent := by
    rintro _ _ _ _ _ _ e ⟨_,p,l,m⟩ ⟨_,q,k,n⟩ z u v
    exact b.coherent e m n _ ((π.mono u).trans l) ((π.mono v).trans k)

variable (b : Through (lifted π D) r) {x : R}

def down (l : x ≤ r) (single : ∀ j u v y z, y ≤ x → z ≤ x →
    b.D j u y → b.D j v z → Compatible (π.proj y) (π.proj z) → u = v) :
    Through D (π.proj x) where
  D j v p := ∃ y ≤ x, p ≤ π.proj y ∧ b.D j v y
  below := by rintro _ _ _ ⟨y,k,e,_⟩; exact e.trans (π.mono k)
  dense j p k := by
    obtain ⟨y,d,e⟩ := π.lift _ _ k
    obtain ⟨z,g,v,m⟩ := b.dense j y (d.trans l)
    exact ⟨_,(π.mono g).trans e,v,z,g.trans d,le_rfl,m⟩
  level := by
    rintro _ _ _ ⟨y,_,d,m⟩
    exact Value.down _ d (b.level m)
  unique := by
    rintro _ _ _ _ _ ⟨y,e,d,m⟩ ⟨z,f,k,n⟩ ⟨s,u,v⟩
    exact single _ _ _ _ _ e f m n ⟨s,u.trans d,v.trans k⟩
  coherent := by
    rintro j k u v _ _ lt ⟨y,e,d,m⟩ ⟨z,f,h,n⟩ s a c
    apply Value.regular
    intro q g
    obtain ⟨w,o,t⟩ := π.lift z q (g.trans (c.trans h))
    obtain ⟨w',o',u',m'⟩ := b.dense j w (o.trans (f.trans l))
    have wq := (π.mono o').trans t
    obtain rfl := single _ _ _ _ _ e (o'.trans (o.trans f)) m m'
      ⟨_,wq.trans (g.trans (a.trans d)),le_rfl⟩
    exact ⟨_,wq,b.coherent lt m' n w' le_rfl (o'.trans o)⟩

theorem split (l : x ≤ r) (no : ¬ Nonempty (Through D (π.proj x))) :
    ∃ j u v y z, y ≤ x ∧ z ≤ x ∧ b.D j u y ∧ b.D j v z ∧
      Compatible (π.proj y) (π.proj z) ∧ u ≠ v := by
  by_contra! h
  exact no ⟨down b l h⟩

end BranchLift

end Continuum.Preparation
end
