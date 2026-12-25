import Continuum.InitialPredicates

/-! # The top and between-height table prescriptions for names -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {x y : Points i} {N : Stem (base i) → Value P}

open FiniteHeight.Tower (predicate cell)
open Iteration.Final (reads reads_iff)

abbrev Stems (m i : ℕ) (P : Type) [Preorder P] :=
  FiniteHeight.Index m → Stem (base i) → Value P

def upperName (A : Arithmetic θ (base i)) (Z : Stems i i P) : Table.Address (base i) → Value P :=
  Function.extend (predicate i) (fun v => relation A (Z v.1) v.2.1 v.2.2.1 v.2.2.2) (fun _ => ⊥)

def lowerName (Y : Cells (i+1) P) : Table.Address (base i) → Value P :=
  Function.extend (cell i) (fun v => Y v.1 v.2.1 v.2.2) (fun _ => ⊥)

theorem upper_slot (A : Arithmetic θ (base i)) (Z : Stems i i P) (j k u v) :
    upperName A Z (predicate i (j,k,u,v)) = relation A (Z j) k u v :=
  (predicate i).injective.extend_apply _ _ _

theorem lower_slot (Y : Cells (i+1) P) (u v b) :
    lowerName Y (cell i (u,v,b)) = Y u v b :=
  (cell i).injective.extend_apply _ _ _

def pullCells (π : Projection R P) (Y : Cells i P) : Cells i R :=
  fun u v b => pull π (Y u v b)

theorem upper_lift (π : Projection R P) (A : Arithmetic θ (base i)) (Z : Stems i i P) :
    upperName A (pullTrees π Z) = fun j => pull π (upperName A Z j) := by
  funext j
  by_cases h : ∃ t, predicate i t = j
  · obtain ⟨⟨k,c,u,v⟩,rfl⟩ := h
    rw [upper_slot,upper_slot]
    exact relation_lift π A (Z k) _ _ _
  · simp only [upperName,Function.extend_apply' _ _ _ h]
    exact Value.ext fun _ => Iff.rfl

theorem lower_lift (π : Projection R P) (Y : Cells (i+1) P) :
    lowerName (pullCells π Y) = fun j => pull π (lowerName Y j) := by
  funext j
  by_cases h : ∃ t, cell i t = j
  · obtain ⟨⟨u,v,b⟩,rfl⟩ := h
    rw [lower_slot,lower_slot]
    rfl
  · simp only [lowerName,Function.extend_apply' _ _ _ h]
    exact Value.ext fun _ => Iff.rfl

theorem top_read {Z : Stems i i P} {X : Cells i P}
    (h : Table.Decodes X (upperName A Z)) (reg : RegularHeight (base i))
    (cl : StationaryName.ClosurePoints (base i) P) (j k u v b) :
    hit X (predicate i (j,k,u,v)) b = lit (relation A (Z j) k u v) b := by
  rw [h.exact reg cl,upper_slot]

theorem lower_read {X : Cells i P} {Y : Cells (i+1) P}
    (h : Table.Decodes X (lowerName Y)) (reg : RegularHeight (base i))
    (cl : StationaryName.ClosurePoints (base i) P) (p : P) : step X Y p := by
  intro u v b
  have eq : hit X (cell i (u,v,b)) = lit (Y u v b) := by
    funext t
    rw [h.exact reg cl,lower_slot]
  rw [eq,reads_iff]
  exact fun _ _ => Iff.rfl

end Continuum.Preparation
end
