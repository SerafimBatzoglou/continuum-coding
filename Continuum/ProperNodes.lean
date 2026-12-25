import Continuum.OrdinalNodes

/-! # The full level-tree axioms at the adjusted cardinal -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

variable {τ : Cardinal.{0}}


variable {a b : Index θ} {u v w : Node θ ρ}

variable {C : Node θ ρ ↪ Index ρ} {r₁ r₂ r₃ : Index ρ}

/-- The ordinal predicates of PredicateValues with an arbitrary
cardinal in place of a fixed ground aleph. -/
structure Proper (Z : Bits ρ P) (p : P) : Prop where
  unary : ∀ q ≤ p, ∀ x v, (Z 0 x v).atCond q ↔
    Continuum.Index.rank v = 0 ∧ (⨆ j, Z 2 x j).atCond q
  onto : ∀ j, (⨆ x, Z 2 x j).atCond p
  disjoint : ∀ q ≤ p, ∀ j k x, (Z 2 x j).atCond q → (Z 2 x k).atCond q → j = k
  typed : ∀ q ≤ p, ∀ x y, (Z 1 x y).atCond q → ∀ r ≤ q,
    ∃ s ≤ r, ∃ j k, (Z 2 x j).atCond s ∧ (Z 2 y k).atCond s ∧ j < k
  trans : ∀ q ≤ p, ∀ x y z, (Z 1 x y).atCond q → (Z 1 y z).atCond q → (Z 1 x z).atCond q
  previous : ∀ q ≤ p, ∀ j k y, j < k → (Z 2 y k).atCond q →
    (⨆ x, Z 2 x j ⊓ Z 1 x y).atCond q
  unique : ∀ q ≤ p, ∀ j x y z, (Z 2 x j).atCond q → (Z 1 x z).atCond q →
    (Z 2 y j).atCond q → (Z 1 y z).atCond q → x = y
  linear : ∀ q ≤ p, ∀ x y z, (Z 1 x z).atCond q → (Z 1 y z).atCond q →
    x = y ∨ (Z 1 x y ⊔ Z 1 y x).atCond q


theorem Proper.original {n : ℕ} {Z : Bits (FiniteHeight.base n) P} (m : Proper Z p) :
    FiniteHeight.Tower.Eval.Proper (i := n) Z p :=
  ⟨m.unary,m.onto,m.disjoint,m.typed,m.trans,m.previous,m.unique,m.linear⟩

theorem Tree.proper (g : Tree B) (inf : ℵ₀ ≤ θ) (C : Node θ ρ ↪ Index ρ) (p : P) :
    Proper (bits C B) p := by
  refine ⟨fun _ _ _ _ => node_bits,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    apply (some_at ..).mpr
    intro q _
    obtain ⟨a⟩ := Index.nonempty inf
    obtain ⟨r,l,b,m,_⟩ := Through.label (B := B) (Through.entry q i (B i) a)
    exact ⟨r,l,_,level_at.mpr ⟨_,m,rfl,rfl⟩⟩
  · intro q _ i j x m n
    obtain ⟨u,_,e,rfl⟩ := level_at.mp m
    obtain ⟨v,_,d,rfl⟩ := level_at.mp n
    exact congrArg Prod.fst (C.injective (e.trans d.symm))
  · intro q _ x y m r l
    obtain ⟨u,v,n,rfl,rfl⟩ := edge_bits.mp m
    obtain ⟨t,w,d,_⟩ := edge_at.mp (Value.down _ l n)
    exact ⟨r,le_rfl,_,_,level_at.mpr ⟨_,t,rfl,rfl⟩,level_at.mpr ⟨_,w,rfl,rfl⟩,d⟩
  · intro q _ x y z m n
    obtain ⟨u,v,t,rfl,rfl⟩ := edge_bits.mp m
    obtain ⟨a,b,w,d,rfl⟩ := edge_bits.mp n
    obtain rfl := C.injective d
    exact edge_bits.mpr ⟨_,_,edge_trans t w,rfl,rfl⟩
  · intro q _ i j y d m
    obtain ⟨v,n,rfl,rfl⟩ := level_at.mp m
    apply (some_at ..).mpr
    intro r l
    obtain ⟨s,k,a,w⟩ := g.previous (Value.down _ l n) d
    exact ⟨s,k,_,level_at.mpr ⟨_,(edge_at.mp w).1,rfl,rfl⟩,edge_bits.mpr ⟨_,_,w,rfl,rfl⟩⟩
  · intro q _ i x y z nx m ny n
    obtain ⟨u,v,t,rfl,rfl⟩ := edge_bits.mp m
    obtain ⟨w,a,b,rfl,d⟩ := edge_bits.mp n
    obtain rfl := C.injective d
    obtain ⟨a,_,e,k⟩ := level_at.mp nx
    obtain rfl := C.injective e
    obtain ⟨a,_,e,k'⟩ := level_at.mp ny
    obtain rfl := C.injective e
    rcases comparable t b with rfl|f|f
    · rfl
    · exact False.elim ((edge_at.mp f).2.2.1.ne (k.trans k'.symm))
    exact False.elim ((edge_at.mp f).2.2.1.ne (k'.trans k.symm))
  intro q _ x y z m n
  obtain ⟨u,v,t,rfl,rfl⟩ := edge_bits.mp m
  obtain ⟨w,a,b,rfl,d⟩ := edge_bits.mp n
  obtain rfl := C.injective d
  rcases comparable t b with rfl|f|f
  · exact Or.inl rfl
  · exact Or.inr (left_at (edge_bits.mpr ⟨_,_,f,rfl,rfl⟩))
  exact Or.inr (right_at (edge_bits.mpr ⟨_,_,f,rfl,rfl⟩))

end Continuum.Preparation.Batch.Grove
end
