import Continuum.FloorUnused

/-! # The selected iteration side visits every ordinal level, including finite levels -/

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

variable {U : NumberedName P} {x y z : Iteration.Label} {v w : Point}

theorem below_trans (m : U.Below p x y) (n : U.Below p y z) : U.Below p x z := by
  rcases m with rfl|m
  · exact n
  rcases n with rfl|n
  · exact Or.inr m
  exact Or.inr ((U.proper p).trans p le_rfl _ _ _ n m)

theorem reaches (l : (U.rel v w).atCond p) (m : (U.node w y).atCond p)
    (n : U.Below p y z) (d : (U.node v x).atCond p) : U.Below p x z := by
  by_cases e : x = z
  · exact Or.inl e
  right
  apply Value.regular
  intro q k
  obtain ⟨r,h,a,b,g,t,f⟩ := l q k
  obtain rfl := U.same g (Value.down _ (h.trans k) d)
  obtain rfl := U.same t (Value.down _ (h.trans k) m)
  exact ⟨r,h,(below_trans f (U.lower n (h.trans k))).resolve_left e⟩

theorem supported (m : i ∈ a.val.supp) :
    (lit (D.sideValue i) b).atCond a ↔ a.val.side i = b := by
  cases b
  · constructor
    · intro h
      exact Bool.eq_false_iff.mpr fun d => h _ le_rfl ((D.supports m).mpr d)
    · intro e c l v
      have same := (l.2.2 _ m).1
      exact Bool.false_ne_true (e.symm.trans (same.symm.trans ((D.supports (l.2.1 m)).mp v)))
  · exact D.supports m

def Visit (i : I) (b : Bool) (j x : Iteration.Label) (a : D.Cond) :=
  let T := number F (pick (i,b))
  let p := (start D).proj a
  i ∈ a.val.supp ∧ a.val.side i = b ∧ (T.Z 2 x j).atCond p ∧
    ∃ y v, (T.rel (a.val.node i) y).atCond p ∧ (T.node y v).atCond p ∧ T.Below p v x

variable {j k : Iteration.Label}

theorem Visit.down (m : Visit i b j x a) (d : c ≤ a) : Visit i b j x c := by
  obtain ⟨h,e,g,y,v,l,t,u⟩ := m
  obtain ⟨eq,z⟩ := d.2.2 _ h
  rw [e] at z
  have r := (start D).mono d
  let T := number F (pick (i,b))
  exact ⟨d.2.1 h,eq.trans e,Value.down _ r g,y,v,T.trans z (Value.down _ r l),
    Value.down _ r t,T.lower u r⟩

theorem Visit.common (m : Visit i b j x a) (n : Visit i b k y a) :
    let T := number F (pick (i,b))
    ∃ p ≤ (start D).proj a, ∃ z, T.Below p z x ∧ T.Below p z y := by
  let T := number F (pick (i,b))
  obtain ⟨p,l,z,d⟩ := T.decide (a.val.node i) ((start D).proj a)
  have f {x j} (w : Visit i b j x a) : T.Below p z x := by
    obtain ⟨_,_,_,r,s,h,v,t⟩ := w
    exact reaches (Value.down _ l h) (Value.down _ l v) (T.lower t l) d
  exact ⟨p,l,z,f m,f n⟩

theorem visit (m : (lit (D.sideValue i) b).atCond a) (j : Iteration.Label) :
    ∃ c ≤ a, ∃ x, Visit i b j x c := by
  have ex : ∃ r ≤ a, i ∈ r.val.supp := by
    by_cases d : i ∈ a.val.supp
    · exact ⟨a,le_rfl,d⟩
    obtain ⟨r,l,h,_⟩ := D.insert_node a i d (Iteration.firstLevel,0)
    exact ⟨r,l,h⟩
  obtain ⟨r,l,h⟩ := ex
  let γ := FiniteHeight.Tower.Syntax.mu j
  have high : j ≤ Iteration.height γ := by
    apply le_of_not_gt
    intro lt
    rw [← Index.rank_lt_rank,Iteration.height,Packing.lift_eq] at lt
    have eq : Index.rank γ = Index.rank j := Packing.lift_eq FiniteHeight.Tower.Syntax.first_eq.le j
    exact (le_max_right _ γ).not_gt (Index.rank_lt_rank.mp (lt.trans_eq eq.symm))
  obtain ⟨u,d,_,n,k,f⟩ := Iteration.Plan.reach r h γ
  have e := (supported k).mp (Value.down _ (d.trans l) m)
  rw [e] at f
  let T := number F (pick (i,b))
  obtain ⟨p,w,s,v⟩ := T.decide (γ,n) ((start D).proj u)
  have valid := T.valid _ _ _ _ v
  have sub : ∃ q ≤ p, ∃ x, (T.Z 2 x j).atCond q ∧ T.Below q s x := by
    rcases high.eq_or_lt with t|t
    · rw [t]
      exact ⟨p,le_rfl,s,valid,Or.inl rfl⟩
    obtain ⟨q,b,x,y,z⟩ := (some_at ..).mp ((T.proper p).previous _ le_rfl _ _ _ t valid) p le_rfl
    exact ⟨q,b,x,y,Or.inr z⟩
  obtain ⟨q,g,x,o,z⟩ := sub
  obtain ⟨c,c₁,c₂⟩ := (start D).lift _ _ (g.trans w)
  obtain ⟨eq,t'⟩ := c₁.2.2 _ k
  rw [e] at t'
  exact ⟨c,c₁.trans (d.trans l),x,c₁.2.1 k,eq.trans e,Value.down _ c₂ o,(γ,n),s,
    T.trans t' (Value.down (T.rel _ _) ((start D).mono c₁) f),Value.down _ (c₂.trans g) v,T.lower z c₂⟩

end Continuum.Preparation.Batch.Floor
end
