import Continuum.ChosenPaths

/-! # A common extension preserving simultaneous entries in every spare coordinate -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {L : I → Levels P θ ρ} {C : I → Value P} {b : I} {τ : Cardinal.{0}}

namespace Sprout
variable {a c d : Sprout L C} {U : Set (Sprout L C)}

variable {X : Type} {idx : X → Index ρ} {W : X → P → Prop} {u : Set I}

def entry (a : Sprout L C) (b : I) (v : Node θ ρ) :=
  Value.const P (v.1 = a.height) ⊓ samePath a.height (a.top b) (branchAt (L b) v)

theorem entry_total (m : b ∈ a.support) : (⨆ v, a.entry b v).atCond a.first := by
  apply (some_at ..).mpr
  intro q d
  obtain ⟨r,l,k,e⟩ := a.valid b m q d
  exact ⟨r,l,(a.height,k),rfl,samePath_at.mpr e⟩

theorem entries_agree {v w : Node θ ρ} (m : (a.entry b v).atCond p) (n : (c.entry b w).atCond p)
    (y : Agree p (min v.1 w.1) (branchAt (L b) v) (branchAt (L b) w)) :
    Agree p (min a.height c.height) (a.top b) (c.top b) := by
  rw [show v.1 = a.height from m.1,show w.1 = c.height from n.1] at y
  exact (((samePath_at.mp m.2).cut (min_le_left _ _)).trans y).trans
    ((samePath_at.mp n.2).symm.cut (min_le_right _ _))

theorem pair (a : Pools P θ τ ρ) (g : ∀ b, Tree (L b)) (cc : ProductCC L)
    (f : X → Sprout L C) (many : Abundant idx W p)
    (down : ∀ x q z, z ≤ q → W x q → W x z)
    (below : ∀ x q, W x q → q ≤ (f x).first)
    (u : Set I) (sz : #u < θ) (N : X → u → Node θ ρ → Value P)
    (protect : ∀ x (b : u), b.val ∈ (f x).support → ∀ r v, (C b.val).atCond r →
      (N x b v).atCond r → ((f x).entry b.val v).atCond r)
    (total : ∀ x q, W x q → ∀ b, (⨆ v, N x b v).atCond q) :
    ∃ z : Sprout L C, ∃ x y, idx x < idx y ∧ z.first ≤ p ∧ W x z.first ∧
      W y z.first ∧ z ≤ f x ∧ z ≤ f y ∧ Overlap L (N x) (N y) z.first := by
  classical
  let s (x : X) := (f x).support
  have small (x) : #(s x) < θ := (f x).small
  obtain ⟨q,l,R,m,r⟩ := a.root_search many small down
  have us : #(R ∪ u : Set I) < θ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt a.reg.aleph0_le m sz)
  let M (x : X) (b : ↥(R ∪ u : Set I)) :=
    if k : b.val ∈ u then N x ⟨b.val,k⟩ else (f x).entry b.val
  obtain ⟨t,k,x,y,lt,h,j,_,_,sub,e⟩ := a.pair r small down cc _ us M (by
    intro x r v w b
    by_cases d : b.val ∈ u
    · simp only [M,dite_eq_left d]
      exact total x r v _
    simp only [M,dite_eq_right d]
    exact Value.down _ (below x r v) (entry_total (w (b.property.resolve_right d))))
  have ok (b) (n : b ∈ (f x).support ∩ (f y).support) (o : P) (ot : o ≤ t)
      (sel : (C b).atCond o) : Agree o (min (f x).height (f y).height) ((f x).top b) ((f y).top b) := by
    let i : ↥(R ∪ u : Set I) := ⟨b,Or.inl (sub n)⟩
    apply Agree.dense
    intro r d
    obtain ⟨v,z,w,b',m,n',g⟩ := e i r (d.trans ot)
    by_cases h : b ∈ u
    · simp only [M,i,dite_eq_left h] at m n'
      have y' := Value.down _ (z.trans d) sel
      exact ⟨v,z,entries_agree (protect x ⟨b,h⟩ n.1 v w y' m)
        (protect y ⟨b,h⟩ n.2 v b' y' n') g⟩
    simp only [M,i,dite_eq_right h] at m n'
    exact ⟨v,z,entries_agree m n' g⟩
  obtain ⟨z,dx,dy,eq⟩ := merge g a.high a.reg.aleph0_le (below _ _ h) (below _ _ j) ok
  refine ⟨z,x,y,lt,?_,?_,?_,dx,dy,?_⟩
  · exact eq.le.trans (k.trans l)
  · exact down _ _ _ eq.le h
  · exact down _ _ _ eq.le j
  intro b o d
  obtain ⟨r,z',v,w,m,n,y⟩ := e ⟨_,Or.inr b.property⟩ o (d.trans eq.le)
  simp only [M,dite_eq_left b.property] at m n
  exact ⟨r,z',v,w,m,n,y⟩

end Sprout
end Continuum.Preparation.Batch.Grove
end
