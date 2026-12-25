import Continuum.NamedNodes

/-! # The order of the generic nodes, normality and splitting -/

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

theorem earlier (m : (edge B u w).atCond p) (n : (edge B v w).atCond p) (d : u.1 < v.1) :
    (edge B u v).atCond p := by
  obtain ⟨s,_,_,x⟩ := edge_at.mp m
  obtain ⟨t,_,_,y⟩ := edge_at.mp n
  exact edge_at.mpr ⟨s,t,d,x.trans (y.symm.cut d.le)⟩

theorem comparable (m : (edge B u w).atCond p) (n : (edge B v w).atCond p) :
    u = v ∨ (edge B u v).atCond p ∨ (edge B v u).atCond p := by
  rcases lt_trichotomy u.1 v.1 with l|l|l
  · exact Or.inr (Or.inl (earlier m n l))
  · obtain ⟨i,b⟩ := u
    obtain ⟨j,d⟩ := v
    obtain rfl := show i = j from l
    obtain ⟨s,_,_,x⟩ := edge_at.mp m
    obtain ⟨t,_,_,y⟩ := edge_at.mp n
    exact Or.inl (Prod.ext rfl (unique_label s t (x.trans y.symm)))
  exact Or.inr (Or.inr (earlier n m l))

theorem Tree.previous (g : Tree B) (m : (node B v).atCond p) (t : i < v.1) :
    ∃ q ≤ p, ∃ b, (edge B (i,b) v).atCond q := by
  have y := (g.same p i v.1 t.le p le_rfl (branchAt B v)).mpr
    (Through.entry p v.1 (B v.1) v.2 |>.cut t.le)
  obtain ⟨q,d,b,n,w⟩ := y.label
  exact ⟨q,d,b,edge_at.mpr ⟨n,Value.down _ d m,t,w.symm⟩⟩

theorem Tree.above (g : Tree B) (m : (node B v).atCond p) (t : v.1 < i) :
    ∃ q ≤ p, ∃ b, (edge B v (i,b)).atCond q := by
  have y := (g.same p v.1 i t.le p le_rfl (branchAt B v)).mp
    (Through.entry p v.1 (B v.1) v.2)
  obtain ⟨q,d,b,w⟩ := y p le_rfl
  obtain ⟨r,l,c,n,z⟩ := Through.label (B := B) (Through.entry q i (B i) b)
  exact ⟨r,l.trans d,c,edge_at.mpr ⟨Value.down _ (l.trans d) m,n,t,
    (w.down l).trans (z.cut t.le)⟩⟩

theorem Tree.split (g : Tree B) (inf : ℵ₀ ≤ θ) (m : (node B v).atCond p)
    (t : v.1 < i) (gap : ∀ j < i, j ≤ v.1) :
    ∃ q ≤ p, ∃ a b, a ≠ b ∧ (edge B v (i,a)).atCond q ∧ (edge B v (i,b)).atCond q := by
  have y := (g.same p v.1 i t.le p le_rfl (branchAt B v)).mp
    (Through.entry p v.1 (B v.1) v.2)
  have c (b) := (g.good p i).split inf t le_rfl gap y b
  obtain ⟨q,l,a,u,e⟩ := Through.label (B := B) (c true)
  obtain ⟨r,d,b,w,z⟩ := Through.label (B := B) ((c false).down l)
  have mem := Value.down _ (d.trans l) m
  refine ⟨r,d.trans l,a,b,?_,edge_at.mpr ⟨mem,Value.down _ d u,t,
    (child_before _ _ _ true).trans ((e.down d).cut t.le)⟩,
    edge_at.mpr ⟨mem,w,t,(child_before _ _ _ false).trans (z.cut t.le)⟩⟩
  rintro rfl
  exact child_conflict _ _ t ((e.down d).trans z.symm)

end Continuum.Preparation.Batch.Grove
end
