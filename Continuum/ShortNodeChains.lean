import Continuum.MovingProducts

/-! # Lower bounds for short named chains in node forcing -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {B : Levels P θ ρ} {v w : Node θ ρ}

def CoherentNodes (B : Levels P θ ρ) (S : Node θ ρ → Value P) (p : P) :=
  ∀ q ≤ p, ∀ v w, (S v).atCond q → (S w).atCond q →
    Agree q (min v.1 w.1) (branchAt B v) (branchAt B w)

theorem Tree.closed (g : Tree B) (bd : Bounded θ P) (reg : RegularHeight ρ) (gap : θ < ρ)
    {S : Node θ ρ → Value P} (sz : ShortSupport θ S p) (ok : CoherentNodes B S p)
    (valid : ∀ q ≤ p, ∀ v, (S v).atCond q → (node B v).atCond q) :
    ∃ q ≤ p, ∃ w, (node B w).atCond q ∧
      ∀ r ≤ q, ∀ v, (S v).atCond r → (edge B v w).atCond r := by
  obtain ⟨q,l,U,small,sub⟩ := sz.cover bd
  obtain ⟨h,tall⟩ := reg.strict_bound (small.trans gap) (fun v => v.val.1)
  let A i x r := r ≤ q ∧ ∃ v, (S v).atCond r ∧ v.1 = i ∧ branchAt B v = x
  have f : Prefixes q h (B h) A := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro _ _ r a k ⟨d,v,m,rfl,rfl⟩
      exact ⟨k.trans d,v,Value.down _ k m,rfl,rfl⟩
    · rintro _ _ r ⟨d,v,m,rfl,rfl⟩
      exact (tall ⟨v,sub r d v m⟩).le
    · rintro r d _ _ ⟨_,v,m,rfl,rfl⟩
      exact (g.same r _ _ (tall ⟨v,sub r d v m⟩).le r le_rfl _).mp (.entry _ _ _ _)
    rintro r d _ _ _ _ ⟨_,v,m,rfl,rfl⟩ ⟨_,w,n,rfl,rfl⟩
    exact ok r (d.trans l) v w m n
  obtain ⟨x,y,w⟩ := f.extend (g.good _ _) reg (by
    intro r _
    refine ⟨r,le_rfl,Prod.fst '' U,mk_image_le.trans_lt small,?_⟩
    rintro z _ _ ⟨_,d,v,m,rfl,rfl⟩
    exact mem_image_of_mem _ (sub z d v m))
  obtain ⟨r,d,k,m,e⟩ := y.label
  refine ⟨r,d.trans l,(h,k),m,?_⟩
  intro z u v n
  have zq := u.trans d
  have t := tall ⟨v,sub z zq v n⟩
  exact edge_at.mpr ⟨valid z (zq.trans l) v n,Value.down _ u m,t,
    (w z zq _ _ ⟨zq,v,n,rfl,rfl⟩).trans ((e.down u).cut t.le)⟩

end Continuum.Preparation.Batch.Grove
end
