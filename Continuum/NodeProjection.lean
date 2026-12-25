import Continuum.ProperNodes

/-! # The ordinal tree predicates commute with further projections -/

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

variable {S : Type} [Preorder S] {π : Projection S P} {s : S}

def moveTree (π : Projection S P) (B : Levels P θ ρ) : Levels S θ ρ :=
  fun i => projectLevel π (B i)

theorem Tree.move {G : Ranked S P ρ} (g : Tree B) (f : G.Fuses τ) :
    Tree (moveTree G.toProjection B) :=
  ⟨fun a i => Good.lift f (g.good (G.proj a) i),
    fun _ i j t => (g.same _ i j t).lift _⟩

theorem node_at : (node B (i,a)).atCond p ↔ ∀ q ≤ p, ∀ b < a, ¬ Agree q i (B i a) (B i b) := by
  constructor
  · exact fun m _ l _ d => taken (Value.down _ l m) d
  intro g q l m
  obtain ⟨r,d,b,w⟩ := (some_at ..).mp m q le_rfl
  exact g r (d.trans l) b.val b.property (samePath_at.mp w)

theorem node_project :
    (node (moveTree π B) v).atCond s ↔ (node B v).atCond (π.proj s) := by
  obtain ⟨i,d⟩ := v
  rw [node_at,node_at]
  constructor
  · intro m q l a k n
    obtain ⟨y,f,g⟩ := π.lift s q l
    exact m y f a k (agree_iff.mpr (n.down g))
  exact fun m _ l a k n => m _ (π.mono l) a k (agree_iff.mp n)

theorem edge_project :
    (edge (moveTree π B) u v).atCond s ↔ (edge B u v).atCond (π.proj s) := by
  rw [edge_at,edge_at,node_project,node_project]
  exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => agree_iff)))

theorem bits_project (π : Projection S P) (C : Node θ ρ ↪ Index ρ) (B : Levels P θ ρ)
    (k : Fin 3) (i j : Index ρ) :
    bits C (moveTree π B) k i j = pull π (bits C B k i j) := by
  apply Value.ext
  intro s
  change _ ↔ (bits C B k i j).atCond (π.proj s)
  have levels (t) (s : S) :
      (bits C (moveTree π B) 2 i t).atCond s ↔ (bits C B 2 i t).atCond (π.proj s) := by
    simp only [level_at,node_project]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · have eq (t) : bits C (moveTree π B) 2 i t = pull π (bits C B 2 i t) :=
      Value.ext (levels t)
    rw [node_bits,node_bits]
    simp only [eq,← pull_join]
    rfl
  · simp only [edge_bits,edge_project]
  exact levels j s

end Continuum.Preparation.Batch.Grove
end
