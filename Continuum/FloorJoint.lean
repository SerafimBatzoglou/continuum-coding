import Continuum.FloorNumbers

/-! # Merging valid iteration conditions over shared product coordinates -/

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

def program (F : Family P J) (L : LabelsAt P V) (X : Type) (pick : I × Bool ↪ J) :
    Iteration.Trees (Base L X) I :=
  fun i b => liftTree (head L X) (number F (pick (i,b))).numbered

variable {a b : Raw (program F L X pick)}

def coordinates (a : Raw (program F L X pick)) := (fun i => pick (i,a.side i)) '' a.supp

def entries (a : Raw (program F L X pick)) : J → N → Value P :=
  Function.extend pick (fun x => mark F (pick x) (a.node x.1)) (fun _ _ => ⊥)

theorem entries_at (a : Raw (program F L X pick)) (i b) :
    entries a (pick (i,b)) = mark F (pick (i,b)) (a.node i) :=
  pick.injective.extend_apply _ _ _

theorem entries_total (a : Raw (program F L X pick)) (p : P) (j) (m : j ∈ coordinates a) :
    (⨆ v, entries a j v).atCond p := by
  obtain ⟨i,_,rfl⟩ := m
  rw [entries_at]
  exact mark_total _ _ _ _

def record (a : Raw (program F L X pick)) : Data L X I := by
  classical
  exact (a.base,⟨fun i => if i ∈ a.supp then some (a.side i) else none,
    a.fin.subset (fun i m => by simpa using m)⟩)

theorem side {z : Data L X I} (l : z ≤ record a) (i) (m : i ∈ a.supp) :
    z.2.val i = some (a.side i) := by
  have e : (record a).2.val i = some (a.side i) := by simp [record,m]
  exact (l.2 i (by simp [Cohen.supp,e])).trans e

theorem meet {z : Data L X I} (l : z ≤ record a) (k : z ≤ record b)
    (fit : ∀ j ∈ coordinates a ∩ coordinates b,
      NodeOverlap (F.B j) (entries a j) (entries b j) z.1.1.first)
    (i : I) (m : i ∈ a.supp) (n : i ∈ b.supp) :
    a.side i = b.side i ∧ ∃ y,
      ((program F L X pick i (a.side i)).rel y (a.node i)).atCond z.1 ∧
      ((program F L X pick i (b.side i)).rel y (b.node i)).atCond z.1 := by
  have e := Option.some.inj ((side l i m).symm.trans (side k i n))
  have h := fit (pick (i,a.side i)) ⟨⟨i,m,rfl⟩,⟨i,n,by rw [e]⟩⟩
  rw [entries_at,entries_at] at h
  refine ⟨e,?_⟩
  rw [← e]
  exact overlap h

variable [LinearOrder I] {D : Plan (program F L X pick)}

def start (D : Plan (program F L X pick)) := compose D.initial (head L X)

theorem joint {a b : D.Cond} {z : Data L X I} (l : z ≤ record a.val) (k : z ≤ record b.val)
    (fit : ∀ j ∈ coordinates a.val ∩ coordinates b.val,
      NodeOverlap (F.B j) (entries a.val j) (entries b.val j) z.1.1.first) :
    ∃ y ≤ a, y ≤ b ∧ (start D).proj y = z.1.1.first ∧ y.val.supp = a.val.supp ∪ b.val.supp := by
  classical
  let T := program F L X pick
  have ex (i : I) : ∃ x,
      (i ∈ a.val.supp → ((T i (a.val.side i)).rel x (a.val.node i)).atCond z.1) ∧
      (i ∈ b.val.supp → ((T i (b.val.side i)).rel x (b.val.node i)).atCond z.1) := by
    by_cases m : i ∈ a.val.supp
    · by_cases n : i ∈ b.val.supp
      · obtain ⟨_,x,h,w⟩ := meet l k fit _ m n
        exact ⟨x,fun _ => h,fun _ => w⟩
      exact ⟨a.val.node i,fun _ => (T _ _).refl _ _,fun q => (n q).elim⟩
    exact ⟨b.val.node i,fun q => (m q).elim,fun _ => (T _ _).refl _ _⟩
  choose f u v using ex
  let y : Raw T := ⟨z.1,_,a.val.fin.union b.val.fin,
    fun i => if i ∈ a.val.supp then a.val.side i else b.val.side i,f⟩
  have ra : y ≤ a.val := ⟨l.1,subset_union_left,fun i h => ⟨ite_eq_left h,u _ h⟩⟩
  have rb : y ≤ b.val := by
    refine ⟨k.1,subset_union_right,fun i h => ⟨?_,v _ h⟩⟩
    by_cases r : i ∈ a.val.supp
    · exact (ite_eq_left r).trans (meet l k fit i r h).1
    exact ite_eq_right r
  have valid : Iteration.Valid D.terms y :=
    fun i m => m.elim (a.property.inherit_at ra) (b.property.inherit_at rb)
  exact ⟨⟨y,valid⟩,ra,rb,rfl,rfl⟩

end Continuum.Preparation.Batch.Floor
end
