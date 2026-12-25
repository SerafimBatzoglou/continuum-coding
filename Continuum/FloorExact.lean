import Continuum.FloorVisits

/-! # Exact generic branch decisions through the whole iteration over the adjusted ground -/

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

variable {F : Family P J} {L : LabelsAt P V} {pick : I × Bool ↪ J}

variable [LinearOrder I] {D : Plan (program F L X pick)} {a c : D.Cond}
  {i : I} {b : Bool} {u : Set J}

variable {j k x y : Iteration.Label}

theorem Visit.unique (m : Visit i b j x a) (n : Visit i b j y a) : x = y := by
  let T := number F (pick (i,b))
  obtain ⟨p,l,z,d,e⟩ := m.common n
  have u := Value.down (T.Z 2 x j) l m.2.2.1
  have v := Value.down (T.Z 2 y j) l n.2.2.1
  rcases d with rfl|d
  · rcases e with rfl|e
    · rfl
    exact (lt_irrefl _ (T.increasing v u e)).elim
  rcases e with rfl|e
  · exact (lt_irrefl _ (T.increasing u v d)).elim
  exact (T.proper p).unique p le_rfl _ _ _ _ u d v e

theorem Visit.coherent (m : Visit i b j x a) (n : Visit i b k y a) (lt : j < k) :
    ((number F (pick (i,b))).Z 1 x y).atCond ((start D).proj a) := by
  let T := number F (pick (i,b))
  apply Value.regular
  intro q l
  obtain ⟨r,s,w⟩ := (start D).lift a q l
  obtain ⟨p,h,z,d,e⟩ := (m.down s).common (n.down s)
  have f := h.trans ((start D).mono s)
  have u := Value.down (T.Z 2 x j) f m.2.2.1
  have v := Value.down (T.Z 2 y k) f n.2.2.1
  have ne : x ≠ y := by
    rintro rfl
    exact lt.ne ((T.proper p).disjoint _ le_rfl _ _ _ u v)
  rcases e with rfl|e
  · exact ⟨p,h.trans w,d.resolve_left (Ne.symm ne)⟩
  rcases d with rfl|d
  · exact (lt.not_gt (T.increasing v u e)).elim
  rcases (T.proper p).linear p le_rfl x y z d e with k|o
  · exact (ne k).elim
  obtain ⟨t,g,k⟩ := o p le_rfl
  rcases k with yes|bad
  · exact ⟨t,g.trans (h.trans w),yes⟩
  exact (lt.not_gt (T.increasing (Value.down _ g v) (Value.down _ g u) bad)).elim

def branch (m : (lit (D.sideValue i) b).atCond a) :
    Grove.Branch (bits F.E (Grove.moveTree (start D) (F.B (pick (i,b))))) a where
  D j x c := c ≤ a ∧ Visit i b j x c
  below g := g.1
  dense j q l := by
    obtain ⟨r,d,x,t⟩ := visit (D := D) (Value.down _ l m) j
    exact ⟨r,d,x,d.trans l,t⟩
  level := by
    rintro _ _ _ ⟨_,h⟩
    rw [Grove.bits_project]
    exact h.2.2.1
  single := by
    rintro _ _ _ _ _ ⟨_,h⟩ ⟨_,g⟩ ⟨z,l,k⟩
    exact (h.down l).unique (g.down k)
  coherent := by
    rintro _ _ _ _ _ _ lt ⟨_,h⟩ ⟨_,g⟩ z l k
    rw [Grove.bits_project]
    exact (h.down l).coherent (g.down k) lt

theorem exact (D : Plan (program F L X pick)) (i : I) (b : Bool) :
    Grove.Exact (Grove.moveTree (start D) (F.B (pick (i,b)))) (lit (D.sideValue i) b) := by
  apply (Grove.Exact.iff_branch F.E).mpr
  intro p
  constructor
  · rintro ⟨m⟩
    apply Value.regular
    intro q l
    by_contra! bad
    have no : ∀ s ≤ q, Avoid s.val {pick (i,b)} := by
      rintro s k _ rfl ⟨j,h,e⟩
      obtain ⟨rfl,g⟩ := Prod.mk.inj (pick.injective e)
      exact bad s k ((supported h).mpr g)
    have t := (F.tree (pick (i,b))).short_lift (Grove.read_finite (start D))
    exact (spare _ no).no_path t le_rfl F.pool.high (x := m.path)
      (fun j => (m.cofinal j).down l)
  exact fun m => ⟨branch m⟩

end Continuum.Preparation.Batch.Floor
end
