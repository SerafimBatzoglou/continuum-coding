import Continuum.BranchQuotient

/-! # Simultaneous compatibility on unused coordinates -/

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

local notation "π₂" => prior L C

theorem spare (s : Pools P θ τ ρ) (g : ∀ b, Tree (L b)) (cc : ProductCC L)
    (rd : ReadLists θ π₂) (small : #u < θ)
    (X : Index ρ → u → Node θ ρ → Value (Sprout L C))
    (tot : ∀ j b, (⨆ v, X j b v).atCond a) :
    ∃ z ≤ a, ∃ i j, i < j ∧ ∀ b : u, ∀ r ≤ z, (C b.val)ᶜ.atCond r.first →
      ∃ y ≤ r, ∃ v w, (X i b v).atCond y ∧ (X j b w).atCond y ∧
        Agree y (min v.1 w.1) (branchAt (moveTree π₂ (L b.val)) v)
          (branchAt (moveTree π₂ (L b.val)) w) := by
  let T := Index ρ × Sprout L C × (u → Node θ ρ → Value P)
  let W (x : T) (q : P) := q ≤ x.2.1.first ∧ x.2.1 ≤ a ∧
    (∀ b, (⨆ v, x.2.2 b v).atCond x.2.1.first) ∧
    ∀ b v y, y ≤ x.2.1 → (x.2.2 b v).atCond y.first → (X x.1 b v).atCond y
  have many : Abundant Prod.fst W a.first := by
    intro q l j
    obtain ⟨z,d,N,h,g⟩ := rd small (X j) (a.move q l)
      (fun b => Value.down _ (a.move_le q l) (tot j b))
    exact ⟨z.first,d.first,(j,z,N),⟨le_rfl,d.trans (a.move_le q l),h,g⟩,le_rfl⟩
  let N (x : T) (b : u) := protect x.2.1 b.val (x.2.2 b)
  obtain ⟨z,x,y,t,_,m,n,zx,zy,w⟩ := pair s g cc (fun x => x.2.1) many
    (fun _ _ _ l e => ⟨l.trans e.1,e.2⟩) (fun _ _ e => e.1) u small N
    (fun _ _ k _ _ => protect_active k)
    (fun _ _ e b => protect_total e.1 (Value.down _ e.1 (e.2.2.1 b)))
  refine ⟨z,zx.trans m.2.1,x.1,y.1,t,?_⟩
  intro b r l h
  obtain ⟨q,k,v,o,hx,hy,e⟩ := w b r.first l.first
  have no := Value.down _ k h
  have d := r.move_le q k
  exact ⟨_,d,v,o,m.2.2.2 b v _ (d.trans (l.trans zx)) (protect_spare no hx),
    n.2.2.2 b o _ (d.trans (l.trans zy)) (protect_spare no hy),agree_iff.mpr e⟩

theorem unused (s : Pools P θ τ ρ) (g : ∀ b, Tree (L b)) (cc : ProductCC L)
    (rd : ReadLists θ π₂) (no : (C b)ᶜ.atCond a.first) :
    SingleCC (moveTree π₂ (L b)) a := by
  intro X tot
  obtain ⟨z,d,i,j,t,e⟩ := spare s g cc rd (u := {b})
    (by rw [mk_singleton]; exact one_lt_aleph0.trans_le s.reg.aleph0_le)
    (fun i _ => X i) (fun i _ => tot i)
  obtain ⟨r,k,m⟩ := e ⟨b,rfl⟩ z le_rfl (Value.down _ d.first no)
  exact ⟨r,k.trans d,i,j,t,m⟩

end Sprout
end Continuum.Preparation.Batch.Grove
end
