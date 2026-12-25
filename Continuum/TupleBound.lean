import Continuum.TupleDecisions

/-! # Sealing a full product over the adjustment with named coordinate choices -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


namespace Stage
variable {a c d : Stage P θ ρ I} {u : Set I} {τ : Cardinal.{0}}
local notation "G" => ranked P θ ρ I

variable {W : Index θ → Stage P θ ρ I → Lines P θ ρ u → Prop} {t : Index θ}

variable {H : Index θ → Trace a u}

variable {E : Index θ ≃ Tag θ}

variable {D : Index θ → u → Index θ → Value P}

variable {X : Lines P θ ρ u} {Y Z : Tuple P ρ u}
    {A : Index ρ → Stage P θ ρ I → Tuple P ρ u → Prop}

theorem Present.labels (v : Present d Y) (dc : d ≤ c) (sub : u ⊆ c.support) :
    ∃ B : u → Index θ → Value P, FunctionAt B d.first ∧ ∀ b k q, (B b k).atCond q →
      Agree q c.height (Y b) (c.top b.val k) := by
  have m (b : u) : Through d.first c.height (c.top b.val) (Y b) :=
    (dc.same b.val (sub b.property) _ le_rfl _).mpr ((v b).cut dc.height)
  obtain ⟨B,g,w⟩ := select (p := d.first)
    (F := fun b k q => Agree q c.height (Y b) (c.top b.val k))
    m (fun _ _ _ _ l t => t.down l)
  exact ⟨B,g,fun b k q f => Agree.dense (w b k q f)⟩

theorem handled_bound (m : ∀ t, Meets (Handled E D A) t (H t))
    (gap : θ < ρ) (bd : Bounded ρ P) (ca : c ≤ a) :
    ∃ q ≤ c.first, ∃ j : Index ρ, ∀ t r, r ≤ q → ∃ z ≤ r, ∃ x ∈ (H t).front.labels,
      z ≤ x.first ∧ ∃ k, k ≠ j ∧ Seals E D A t x ((H t).line x) k := by
  let F t k q := ∃ x ∈ (H t).front.labels, q ≤ x.first ∧ Seals E D A t x ((H t).line x) k
  obtain ⟨q,l,S,small,v⟩ := Bounded.dense bd (p := c.first) ((mk_ord_toType _).trans_lt gap)
    (F := F) (by
      intro t r k
      obtain ⟨z,y,x,g,b⟩ := (H t).available (k.trans ca.first)
      obtain ⟨i,e⟩ := (m t x g).2
      exact ⟨z,y,i,x,g,b,e⟩) (by
      rintro t k p r l ⟨x,g,h,e⟩
      exact ⟨x,g,l.trans h,e⟩)
  have ex : ∃ j, j ∉ S := by
    by_contra! h
    have u : S = Set.univ := eq_univ_of_forall h
    rw [u,mk_univ,mk_ord_toType] at small
    exact (lt_irrefl _ small)
  obtain ⟨j,n⟩ := ex
  refine ⟨q,l,j,?_⟩
  intro t r d
  obtain ⟨z,k,i,y,x,g,b,h⟩ := v t r d
  exact ⟨z,k,x,g,b,i,fun e => n (e ▸ y),h⟩

theorem Decisions.impossible (dec : Decisions a A) (s : Resources P θ ρ) (f : (G).Fuses τ)
    (reg : θ.IsRegular) (gap : θ < ρ) (sub : u ⊆ a.support) (sz : #u < θ) : False := by
  obtain ⟨E⟩ := labels s.inf
  obtain ⟨D,fn,all⟩ := schedule s reg sz E
  obtain ⟨H,m,c,ca,up,last⟩ := (dec.act s f.reg sub E fn).cap s f reg gap sub E
  have bd : Bounded ρ P := by
    rw [f.succ]
    exact bound_succ f.inf f.coll
  obtain ⟨q,l,j,w⟩ := handled_bound m gap bd ca
  obtain ⟨d,g,Y,v,y⟩ := dec.dense j _ ((c.move_le q l).trans ca)
  have dc := g.trans (c.move_le q l)
  obtain ⟨B,b,read⟩ := v.labels dc (sub.trans ca.supp)
  obtain ⟨p,r,t,e⟩ := all B d.first b
  obtain ⟨z,h,x,n,k,i,ne,forced⟩ := w t p (r.trans g.first)
  have zd := h.trans r
  have zc := zd.trans dc.first
  have zx := up t x n ⟨z,zc,k⟩
  have dx : d.move z zd ≤ x := zx.2 _ ((d.move_le z zd).trans dc) k
  have yz : Present (d.move z zd) Y := fun b => (v b).down zd
  apply ne
  refine forced _ dx Y yz ?_ j (dec.stable j _ _ _ _ (d.move_le z zd)
    (dc.trans ca) y (fun _ => .refl _ _ _))
  intro b o r rz f
  obtain ⟨ot,bo⟩ := e b o r (rz.trans h) f
  have match' := last t x n r (rz.trans zc) (rz.trans k) b o ot.le
  exact ⟨ot,match'.symm.trans (((read b o r bo).cut zx.1.le).symm)⟩

end Stage
end Continuum.Preparation.Batch.Grove
end
