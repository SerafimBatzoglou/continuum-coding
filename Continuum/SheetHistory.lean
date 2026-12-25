import Continuum.SheetFronts

/-! # Coherent histories for a projection with local lower bounds -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
variable {P R : Type} [Preorder P] [Preorder R] {κ τ : Cardinal.{0}} {I : Type}
    {p q : P} {a c d : R} {U : Set R}

namespace Ranked
variable {G : Ranked R P κ}

theorem Chain.lower [LinearOrder I] {H : I → Front G a} (ok : Chain H)
    (s : G.Fuses τ) (small : #I < κ) (l : p ≤ (G.proj a)) :
    ∃ c ≤ a, (G.proj c) ≤ p ∧ ∀ i x, x ∈ (H i).labels → G.Beyond c x := by
  obtain ⟨q,d,U,sz,m,sub,cov⟩ := collect_fronts s.coll s.inf s.succ H small p
  obtain ⟨c,e,v⟩ := s.lower (ok.coherent sub) sz a m q (d.trans l)
  refine ⟨c,(v a m).le ((e.trans d).trans l),e.trans d,fun i x n g => ?_⟩
  obtain ⟨r,y,z⟩ := g
  exact v x (cov i x n ⟨r,y.trans e,z⟩) ⟨r,y,z⟩

variable {W : R → Prop}

theorem next_front (s : G.Fuses τ) (dense : ∀ c ≤ a, ∃ d ≤ c, W d)
    (h : Index κ) (H : Iio h → Front G a) :
    ∃ f : Front G a, f.Meets W ∧ (Chain H → ∀ i, f.Follows (H i)) := by
  let Good (c : R) := c ≤ a ∧ (G.rank a) < (G.rank c) ∧ W c ∧
    (Chain H → ∀ i x, x ∈ (H i).labels → G.Beyond c x)
  let T := {p | ∃ c, (G.proj c) = p ∧ Good c}
  have many (p : P) (l : p ≤ (G.proj a)) : ∃ q ≤ p, q ∈ T := by
    have ex : ∃ c ≤ a, (G.proj c) ≤ p ∧ (Chain H → ∀ i x, x ∈ (H i).labels → G.Beyond c x) := by
      by_cases g : Chain H
      · obtain ⟨c,d,e,f⟩ := g.lower s (Index.small h) l
        exact ⟨c,d,e,fun _ => f⟩
      obtain ⟨c,v,t⟩ := G.lift a p l
      exact ⟨c,v,t,fun ok => False.elim (g ok)⟩
    obtain ⟨c,d,e,f⟩ := ex
    obtain ⟨b,k,_,t⟩ := s.advance (le_refl (G.proj c))
    obtain ⟨z,y,w⟩ := dense b (k.trans d)
    have zc := y.trans k
    exact ⟨(G.proj z),(G.mono zc).trans e,z,rfl,zc.trans d,((G.mono_rank d).trans_lt t).trans_le (G.mono_rank y),w,
      fun ok i x m => (f ok i x m).trans zc⟩
  obtain ⟨U,sub,anti,pred⟩ := antichain T
  choose v eq g using fun i : U => sub i.property
  let f : Front G a := {
    labels := range v
    below := by rintro _ ⟨i,rfl⟩; exact ⟨(g i).1,(g i).2.1⟩
    unique := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ co
      rw [eq,eq] at co
      exact congrArg v (Subtype.ext (by
        by_contra n
        exact anti i.property j.property n co))
    pred := by
      intro p l
      obtain ⟨q,k,t⟩ := many p l
      obtain ⟨r,m,z,u,w⟩ := pred q t
      exact ⟨_,mem_range_self (⟨r,m⟩ : U),z,u.trans k,by rwa [eq]⟩ }
  refine ⟨f,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (g i).2.2.1
  · rintro ok i _ ⟨j,rfl⟩
    exact (g j).2.2.2 ok i



theorem history (s : G.Fuses τ) (a : R) (F : Index κ → R → Prop)
    (dense : ∀ i c, c ≤ a → ∃ d ≤ c, F i d) :
    ∃ H : Index κ → Front G a, Chain H ∧ ∀ i, (H i).Meets (F i) := by
  choose next meets ok using fun i => next_front s (dense i) i
  let H := wellFounded_lt.fix (C := fun _ : Index κ => Front G a)
    (fun i prev => next i (fun j => prev j.val j.property))
  have eq (i) : H i = next i (fun j => H j.val) := WellFounded.fix_eq _ _ _
  have aux (k : Index κ) : ∀ j < k, (H k).Follows (H j) := by
    induction k using WellFounded.induction (wellFounded_lt (α := Index κ)) with
    | h k ih =>
      intro j d
      rw [eq k]
      exact ok k (fun i => H i.val) (fun i j => ih j.val j.property i.val) ⟨j,d⟩
  exact ⟨H,fun i j d => aux j i d,fun i => by rw [eq]; exact meets _ _⟩

theorem meets_short (s : G.Fuses τ) (a : R) (small : #I < κ)
    (F : I → R → Prop) (dense : ∀ i c, c ≤ a → ∃ d ≤ c, F i d) :
    ∃ c ≤ a, ∀ i, ∃ f : Front G a, f.Meets (F i) ∧ ∀ x ∈ f.labels, G.Beyond c x := by
  obtain ⟨e⟩ := (le_def _ _).mp (small.le.trans_eq (mk_ord_toType κ).symm)
  let W := Function.extend e F (fun _ _ => True)
  have eq (i : I) : W (e i) = F i := e.injective.extend_apply _ _ _
  obtain ⟨H,ok,meets⟩ := history s a W (by
    intro i x l
    by_cases b : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := b
      rw [eq]
      exact dense j x l
    · unfold W
      rw [Function.extend_apply' _ _ _ b]
      exact ⟨x,le_rfl,trivial⟩)
  obtain ⟨h,v⟩ := s.reg.strict_bound small e
  have ch : Chain (fun i : Iio h => H i.val) := fun i j => ok i.val j.val
  obtain ⟨c,l,_,g⟩ := ch.lower s (Index.small h) (le_refl (G.proj a))
  exact ⟨c,l,fun i => ⟨H (e i),eq i ▸ meets (e i),g ⟨_,v i⟩⟩⟩

end Ranked
end Continuum.Preparation.Batch
end

noncomputable section
namespace Continuum.Preparation.Batch.TableOrder
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (pick_at left_at right_at)
open Iteration.Final (Same)
open FiniteHeight.Values (Jech615)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {E : Books κ μ P} {D : Address κ μ → Value P} {p q r : P}
    {h i j : Index κ} {b : Address κ μ} {x y : Bool} {S : Set (Address κ μ)}


namespace Sheet
variable {a c : Sheet E D}


variable {U : Set (Sheet E D)} {d : Sheet E D}

variable {τ : Cardinal.{0}} {I : Type}

structure Settings (E : Books κ μ P) (τ : Cardinal.{0}) : Prop where
  inf : ℵ₀ ≤ τ
  succ : κ = Order.succ τ
  cp : ClosurePoints κ P
  coll : CollectsAt τ P
  bij : ∀ b p, BijAt p (E b)

variable {W : Sheet E D → Prop}

omit [Nonempty P] in
theorem Settings.reg (s : Settings E τ) : RegularHeight κ := by
  rw [s.succ]
  exact ⟨isRegular_succ s.inf,s.inf.trans_lt (Order.lt_succ _)⟩


/-- Projection and height of the named table. -/
def ranked (E : Books κ μ P) (D : Address κ μ → Value P) : Ranked (Sheet E D) P κ where
  toProjection := prior E D
  rank := height
  mono_rank u := u.height

theorem Settings.fuses (s : Settings E τ) : (ranked E D).Fuses τ := by
  refine ⟨s.inf,s.succ,s.coll,?_⟩
  intro U coh sz a m p l
  have u : Coherent U := fun x v y w z q d k =>
    coh x v y w z (y.move q k) (y.move_le q k) d
  obtain ⟨c,b,g⟩ := u.lower s.reg s.cp s.bij sz m l
  refine ⟨c,b,?_⟩
  intro x v h
  obtain ⟨t,f⟩ := g x v h
  refine ⟨t,fun y d k => ?_⟩
  exact (move_mono le_rfl d.first d).trans (f y.first d.first d.first k)

abbrev Front (a : Sheet E D) := (ranked E D).Front a

def Chain [LinearOrder I] (H : I → Front a) := Ranked.Chain H

theorem history (s : Settings E τ) (a : Sheet E D) (F : Index κ → Sheet E D → Prop)
    (dense : ∀ i c, c ≤ a → ∃ d ≤ c, F i d) :
    ∃ H : Index κ → Front a, Chain H ∧ ∀ i, (H i).Meets (F i) :=
  Ranked.history s.fuses a F dense

end Sheet
end Continuum.Preparation.Batch.TableOrder
end
