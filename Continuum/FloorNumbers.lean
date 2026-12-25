import Continuum.SharedFinite

/-! # Reading a numbered node as a named path in the bottom product -/

noncomputable section
namespace Continuum.Preparation.Batch.Floor
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (left_at right_at pick_at)
open FiniteHeight (base)
open Iteration (Point Label NumberedName Raw Plan)
open Iteration.Prescribe (LabelsAt compose)
open Grove (Node Levels Tree ProductCC bits Agree branchAt)
open Bottom (Base Data head prior traces liftTree)
variable {P R I J V X Y : Type} [Preorder P] [Preorder R] {p q : P}
local notation "μ₁" => base 1
local notation "N" => Node (height 0) μ₁

structure Family (P J : Type) [Preorder P] where
  B : J → Levels P (height 0) μ₁
  E : N ↪ Iteration.Label
  tree : ∀ j, Tree (B j)
  prod : ProductCC B
  lists : NoLists P
  pool : Pools P (height 0) (width 0) μ₁

variable (F : Family P J)

def number (j : J) := ((F.tree j).input F.lists F.E).number

def mark (j : J) (x : Point) (v : N) := (number F j).node x (F.E v)

variable {F} {j : J} {x y : Point} {v w : N}

theorem mark_valid (m : (mark F j x v).atCond p) :
    (Grove.node (F.B j) v).atCond p ∧ v.1 = Iteration.height x.1 := by
  have g := (number F j).valid _ _ _ _ m
  change (bits F.E (F.B j) 2 (F.E v) (Iteration.height x.1)).atCond p at g
  obtain ⟨w,a,e,k⟩ := Grove.level_at.mp g
  obtain rfl := F.E.injective e
  exact ⟨a,k⟩

theorem mark_total (F : Family P J) (j : J) (x : Point) (p : P) :
    (⨆ v, mark F j x v).atCond p := by
  apply (some_at ..).mpr
  intro q _
  obtain ⟨r,l,y,m⟩ := (number F j).decide x q
  have g := (number F j).valid _ _ _ _ m
  change (bits F.E (F.B j) 2 y (Iteration.height x.1)).atCond r at g
  obtain ⟨v,_,rfl,_⟩ := Grove.level_at.mp g
  exact ⟨r,l,v,m⟩

theorem mark_below (a : (mark F j x v).atCond p) (b : (mark F j y w).atCond p)
    (le : w.1 ≤ v.1) (h : Agree p w.1 (branchAt (F.B j) v) (branchAt (F.B j) w)) :
    ((number F j).rel x y).atCond p := by
  apply (number F j).known a b
  have u := (mark_valid a).1
  have t := (mark_valid b).1
  rcases le.eq_or_lt with e|e
  · obtain ⟨i,m⟩ := v
    obtain ⟨k,n⟩ := w
    obtain rfl := show k = i from e
    exact Or.inl (congrArg F.E (Prod.ext rfl (Grove.unique_label u t h)))
  exact Or.inr (Grove.edge_bits.mpr ⟨w,v,Grove.edge_at.mpr ⟨t,u,e,h.symm⟩,rfl,rfl⟩)

theorem overlap_below (h : NodeOverlap (F.B j) (mark F j x) (mark F j y) p)
    (l : Iteration.height y.1 ≤ Iteration.height x.1) :
    ((number F j).rel x y).atCond p := by
  apply Value.regular
  intro q d
  obtain ⟨r,k,v,w,a,b,e⟩ := h q d
  have t : w.1 ≤ v.1 := by rw [(mark_valid a).2,(mark_valid b).2]; exact l
  rw [min_eq_right t] at e
  exact ⟨r,k,mark_below a b t e⟩

theorem overlap (h : NodeOverlap (F.B j) (mark F j x) (mark F j y) p) :
    ∃ z, ((number F j).rel z x).atCond p ∧ ((number F j).rel z y).atCond p := by
  rcases le_total (Iteration.height y.1) (Iteration.height x.1) with l|l
  · exact ⟨x,(number F j).numbered.refl _ _,overlap_below h l⟩
  have s : NodeOverlap (F.B j) (mark F j y) (mark F j x) p := by
    intro q d
    obtain ⟨r,k,v,w,a,b,e⟩ := h q d
    exact ⟨r,k,w,v,b,a,by rw [min_comm]; exact e.symm⟩
  exact ⟨y,overlap_below s l,(number F j).numbered.refl _ _⟩

end Continuum.Preparation.Batch.Floor
end
