import Continuum.FloorChain

/-! # Independence of unused products on every prefix cone of the actual iteration -/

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

def Independent (π : Projection R P) (F : Family P J) (u : Set J) (r : R) :=
  ∀ (X : Index μ₁ → u → N → Value R), (∀ j b, (⨆ v, X j b v).atCond r) →
    ∃ q ≤ r, ∃ j k, j < k ∧ Grove.Overlap
      (fun i => Grove.moveTree π (F.B i)) (X j) (X k) q

theorem unused (π : Projection R P) (embed : R → D.Cond)
    (eq : ∀ r, π.proj r = (start D).proj (embed r))
    (join : ∀ r s z, z ≤ embed r → z ≤ embed s →
      ∃ y ≤ r, y ≤ s ∧ π.proj y ≤ (start D).proj z)
    (sz : #u < height 0) (a : R) (no : ∀ r ≤ a, Avoid (embed r).val u) :
    Independent π F u a := by
  classical
  intro X tot
  let U := Index μ₁ × R × (u → N → Value P)
  let W (x : U) q := q ≤ π.proj x.2.1 ∧ x.2.1 ≤ a ∧
    (∀ b, (⨆ v, x.2.2 b v).atCond (π.proj x.2.1)) ∧
    ∀ b v y, y ≤ x.2.1 → (x.2.2 b v).atCond (π.proj y) → (X x.1 b v).atCond y
  have many : Abundant Prod.fst W (π.proj a) := by
    intro q l j
    obtain ⟨b,k,e⟩ := π.lift _ _ l
    obtain ⟨z,d,M,h,g⟩ := Grove.read_finite π sz (X j) b (fun i => Value.down _ k (tot j i))
    exact ⟨_,(π.mono d).trans e,(j,z,M),⟨le_rfl,d.trans k,h,g⟩,le_rfl⟩
  let C (x : U) (j : J) := if m : j ∈ u then x.2.2 ⟨j,m⟩ else fun _ => ⊥
  obtain ⟨z,x,y,g,_,hx,hy,l,d,_,w⟩ := pair (D := D) (fun x => embed x.2.1) many
    (fun _ _ _ l e => ⟨l.trans e.1,e.2⟩) (fun _ _ e => e.1.trans_eq (eq _)) sz C (by
      intro x q e
      refine ⟨no _ e.2.1,?_⟩
      intro j m
      simp only [C,dite_eq_left m]
      exact Value.down _ e.1 (e.2.2.1 ⟨j,m⟩))
  obtain ⟨r,m,n,o⟩ := join _ _ z l d
  refine ⟨r,m.trans hx.2.1,x.1,y.1,g,?_⟩
  intro b t k
  have e := w b.val b.property
  simp only [C,dite_eq_left b.property] at e
  obtain ⟨p,f,v,b',hv,hb,a⟩ := e _ ((π.mono k).trans o)
  obtain ⟨c,s,z⟩ := π.lift t p f
  exact ⟨c,s,v,b',hx.2.2.2 b v c (s.trans (k.trans m)) (Value.down _ z hv),
    hy.2.2.2 b b' c (s.trans (k.trans n)) (Value.down _ z hb),Grove.agree_iff.mpr (a.down z)⟩

theorem prefix_unused (D : Plan (program F L X pick)) {A : Set I} (init : IsLowerSet A)
    (sz : #u < height 0) (p : D.Prefix A) (no : ∀ q ≤ p, Avoid q.val u) :
    Independent (compose (D.baseMap A) (head L X)) F u p := by
  refine unused _ (D.includeStage A) (fun _ => rfl) ?_ sz p no
  intro r s z l k
  exact ⟨(D.restrictTo init).proj z, Raw.restrict_le l r.property.2,
    Raw.restrict_le k s.property.2,le_rfl⟩

theorem spare (j : J) (no : ∀ q ≤ a, Avoid q.val {j}) :
    Grove.SingleCC (Grove.moveTree (start D) (F.B j)) a := by
  intro X tot
  have g : #({j} : Set J) < height 0 := by rw [mk_singleton]; exact one_lt_aleph0
  obtain ⟨r,l,i,k,t,e⟩ := unused (start D) id (fun _ => rfl)
    (fun _ _ z l k => ⟨z,l,k,le_rfl⟩) g a no (fun i _ => X i) (fun _ _ => tot _)
  obtain ⟨q,d,h⟩ := e ⟨j,rfl⟩ r le_rfl
  exact ⟨q,d.trans l,i,k,t,h⟩

end Continuum.Preparation.Batch.Floor
end
