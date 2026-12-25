import Continuum.PathExclusion

/-! # Equivalence of paths and branch certificates for the ordinal predicates -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {B : Levels P θ ρ} {v w : Node θ ρ}

variable {C : Node θ ρ ↪ Index ρ} {n : ℕ}

structure Branch (Z : Bits ρ P) (p : P) where
  D : Index ρ → Index ρ → P → Prop
  below : ∀ {i x q}, D i x q → q ≤ p
  dense : ∀ i q, q ≤ p → ∃ r ≤ q, ∃ x, D i x r
  level : ∀ {i x q}, D i x q → (Z 2 x i).atCond q
  single : ∀ {i x y q r}, D i x q → D i y r → Compatible q r → x = y
  coherent : ∀ {i j x y q r}, i < j → D i x q → D j y r →
    ∀ z ≤ q, z ≤ r → (Z 1 x y).atCond z

theorem Branch.original {Z : Bits (FiniteHeight.base n) P} :
    Nonempty (Branch Z p) ↔ Nonempty (FiniteHeight.Tower.Eval.Through (i := n) Z p) := by
  constructor
  · rintro ⟨b⟩
    exact ⟨⟨b.D,b.below,b.dense,b.level,b.single,b.coherent⟩⟩
  rintro ⟨b⟩
  exact ⟨⟨b.D,b.below,b.dense,b.level,b.unique,b.coherent⟩⟩

def CofinalPath.branch (m : CofinalPath B p x) (C : Node θ ρ ↪ Index ρ) :
    Branch (bits C B) p where
  D i u q := q ≤ p ∧ ∃ a, C (i,a) = u ∧ (node B (i,a)).atCond q ∧ Agree q i x (B i a)
  below g := g.1
  dense i q l := by
    obtain ⟨r,d,a,n,y⟩ := ((m i).down l).label
    exact ⟨r,d,_,d.trans l,a,rfl,n,y⟩
  level := by
    rintro i _ q ⟨_,a,rfl,n,_⟩
    exact level_at.mpr ⟨_,n,rfl,rfl⟩
  single := by
    rintro i _ _ q r ⟨_,a,rfl,n,y⟩ ⟨_,b,rfl,k,w⟩ ⟨z,d,e⟩
    obtain rfl := unique_label (Value.down _ d n) (Value.down _ e k)
      ((y.down d).symm.trans (w.down e))
    rfl
  coherent := by
    rintro i j _ _ q r t ⟨_,a,rfl,n,y⟩ ⟨_,b,rfl,k,w⟩ z d e
    exact edge_bits.mpr ⟨_,_,edge_at.mpr ⟨Value.down _ d n,Value.down _ e k,t,
      (y.down d).symm.trans ((w.down e).cut t.le)⟩,rfl,rfl⟩

namespace Branch
variable (b : Branch (bits C B) p)

def path : Path P ρ := fun i => Value.close fun q =>
  ∃ v r, q ≤ r ∧ b.D v.1 (C v) r ∧ i < v.1 ∧ (branchAt B v i).atCond q

theorem compare (a : b.D v.1 (C v) q) (d : b.D w.1 (C w) r)
    (t : v.1 < w.1) (l : i < v.1) {z} (y : z ≤ q) (e : z ≤ r) :
    Same z (branchAt B v i) (branchAt B w i) := by
  obtain ⟨u,x,g,f,h⟩ := edge_bits.mp (b.coherent t a d _ y e)
  obtain rfl := C.injective f
  obtain rfl := C.injective h
  exact (edge_at.mp g).2.2.2 i l

theorem agree (a : b.D v.1 (C v) q) : Agree q v.1 b.path (branchAt B v) := by
  intro i lt r l
  constructor
  · intro g
    apply Value.regular
    intro y d
    obtain ⟨z,k,w,t,e,m,u,h⟩ := g y d
    have zq := k.trans (d.trans l)
    rcases lt_trichotomy v.1 w.1 with f|f|f
    · exact ⟨z,k,(b.compare a m f lt zq e z le_rfl).mpr h⟩
    · rw [← f] at m
      obtain rfl := C.injective (b.single a m ⟨_,zq,e⟩)
      exact ⟨z,k,h⟩
    exact ⟨z,k,(b.compare m a f u e zq z le_rfl).mp h⟩
  exact fun w s d => ⟨s,le_rfl,v,q,d.trans l,a,lt,Value.down _ d w⟩

theorem cofinal : CofinalPath B p b.path := by
  intro i q l
  obtain ⟨r,d,a,m⟩ := b.dense i q l
  obtain ⟨⟨j,k⟩,_,rfl,rfl⟩ := level_at.mp (b.level m)
  exact ⟨r,d,k,b.agree m⟩

end Branch

theorem SingleCC.no_branch (cc : SingleCC B p) (g : Tree B) (inf : ℵ₀ ≤ θ)
    (reg : RegularHeight ρ) (b : Branch (bits C B) p) : False :=
  cc.no_path g inf reg b.cofinal

end Continuum.Preparation.Batch.Grove
end
