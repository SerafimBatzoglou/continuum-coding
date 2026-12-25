import Continuum.FloorJoint

/-! # Quotient ccc and simultaneous compatibility on additional unused coordinates -/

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

def Avoid (a : Raw (program F L X pick)) (u : Set J) :=
  ∀ j ∈ u, j ∉ coordinates a

theorem pair {idx : Y → Index μ₁} {W : Y → P → Prop}
    (x : Y → D.Cond) (many : Abundant idx W p)
    (down : ∀ i q r, r ≤ q → W i q → W i r)
    (le : ∀ i q, W i q → q ≤ (start D).proj (x i))
    (sz : #u < height 0) (M : Y → J → N → Value P)
    (sp : ∀ i q, W i q → Avoid (x i).val u ∧ ∀ j ∈ u, (⨆ v, M i j v).atCond q) :
    ∃ z : D.Cond, ∃ i j, idx i < idx j ∧ (start D).proj z ≤ p ∧ W i ((start D).proj z) ∧
      W j ((start D).proj z) ∧ z ≤ x i ∧ z ≤ x j ∧ z.val.supp = (x i).val.supp ∪ (x j).val.supp ∧
      ∀ b ∈ u, NodeOverlap (F.B b) (M i b) (M j b) ((start D).proj z) := by
  classical
  let S (i) := coordinates (x i).val ∪ u
  let K (i : Y) (j : J) := if j ∈ u then M i j else entries (x i).val j
  have small (i) : #(S i) < height 0 :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt le_rfl
      (lt_aleph0_iff_set_finite.mpr ((x i).val.fin.image _)) sz)
  have total (i q) (h : W i q) (b) (m : b ∈ S i) : (⨆ v, K i b v).atCond q := by
    by_cases v : b ∈ u
    · simp only [K,ite_eq_left v]
      exact (sp _ _ h).2 _ v
    simp only [K,ite_eq_right v]
    exact entries_total _ _ _ (m.resolve_right v)
  have tr : TraceRule (height 0) (prior L X I) ((V ⊕ X) ⊕ I) := by
    simpa only [FiniteHeight.base0] using! traces L X I
  obtain ⟨w,i,j,n,l,hi,hj,wi,wj,o⟩ := F.pool.shared tr (fun i => record (x i).val) many
    down le F.prod S small K total
  obtain ⟨z,k,g,e,s⟩ := joint (D := D) wi wj (by
    intro b m
    have r := o b ⟨Or.inl m.1,Or.inl m.2⟩
    have v : b ∉ u := fun h => (sp i _ hi).1 b h m.1
    simpa only [K,ite_eq_right v] using! r)
  refine ⟨z,i,j,n,?_⟩
  rw [e]
  refine ⟨l,hi,hj,k,g,s,?_⟩
  intro b m
  simpa only [K,ite_eq_left m] using! o b ⟨Or.inr m,Or.inr m⟩

theorem quotient (D : Plan (program F L X pick)) : (start D).QuotientCC μ₁ := by
  intro p Y act bad
  by_contra! no
  let W (a : Index μ₁ × D.Cond) (q : P) :=
    q ≤ (start D).proj a.2 ∧ (Y a.1 a.2).atCond q
  have many : Abundant Prod.fst W p := by
    intro q l b
    obtain ⟨r,k,i,x,g,m⟩ := no q l b
    obtain ⟨s,d,u⟩ := act r (k.trans l) i x g _ le_rfl
    exact ⟨s,d.trans k,(i,x),⟨u,Value.down _ d g⟩,m⟩
  obtain ⟨z,a,b,n,l,ha,hb,za,zb,_⟩ := pair (D := D) (u := ∅) Prod.snd many
    (fun _ _ _ l m => ⟨l.trans m.1,Value.down _ l m.2⟩) (fun _ _ m => m.1)
    (lt_aleph0_iff_set_finite.mpr finite_empty) (fun _ _ _ => ⊥)
    (fun _ _ _ => ⟨fun _ h => h.elim,fun _ h => h.elim⟩)
  exact bad _ l _ _ n.ne _ _ ha.2 hb.2 z za zb (le_cone.mp le_rfl)

end Continuum.Preparation.Batch.Floor
end
