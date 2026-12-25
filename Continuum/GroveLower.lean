import Continuum.GroveCoherence

/-! # Simultaneous lower bounds on the whole preceding cone for the tree order -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

namespace Stage
variable {a c : Stage P θ ρ I} {S : Set (Stage P θ ρ I)} {b : I}

theorem Coherent.local_level (coh : Coherent S) (s : Resources P θ ρ)
    (bound : ∀ a ∈ S, a.height ≤ h) (b : I) (p : P) :
    ∃ q ≤ p, ∃ T, Good q h T ∧ Tracks q h S b T := by
  let A := {i | ∃ q ≤ p, ∀ a ∈ S, b ∈ a.support → Compatible q a.first → a.height ≤ i}
  have top : h ∈ A := ⟨p,le_rfl,fun a m _ _ => bound a m⟩
  obtain ⟨j,⟨q,l,f⟩,least⟩ := wellFounded_lt.has_min A ⟨h,top⟩
  have jh := le_of_not_gt (least h top)
  by_cases e : ∃ a ∈ S, b ∈ a.support ∧ Compatible q a.first ∧ a.height = j
  · obtain ⟨a,m,u,⟨r,d,k⟩,rfl⟩ := e
    obtain ⟨T,v,g⟩ := raise s ((a.good b u).down k) jh
    refine ⟨r,d.trans l,T,v,?_⟩
    intro c n w z y t
    have le := f c n w ⟨z,y.trans d,t⟩
    rw [min_eq_left (bound c n)]
    exact (coh.compare n m w u t (y.trans k) le_rfl le).trans ((g.down y).cut le)
  have later : Later q j S b := by
    intro r d i t
    have bad : ¬ ∀ a ∈ S, b ∈ a.support → Compatible r a.first → a.height ≤ i :=
      fun g => least i ⟨r,d.trans l,g⟩ t
    push Not at bad
    obtain ⟨a,m,u,⟨z,y,k⟩,w⟩ := bad
    exact ⟨z,y,a,m,u,k,w⟩
  obtain ⟨B,n,v⟩ := coh.levels later
  obtain ⟨T,g,t⟩ := next_level s n
  obtain ⟨U,m,d⟩ := raise s t jh
  refine ⟨q,l,U,m,?_⟩
  intro a w u r k y
  have co : Compatible q a.first := ⟨r,k,y⟩
  have lt := (f a w u co).lt_of_ne (fun eq => e ⟨a,w,u,co,eq⟩)
  have z := v a.height lt a w u r k y
  rw [min_self] at z
  rw [min_eq_left (bound a w)]
  exact z.trans (((g a.height lt).trans (d.cut lt.le)).down k)

theorem Coherent.common_level (coh : Coherent S) (s : Resources P θ ρ)
    (bound : ∀ a ∈ S, a.height ≤ h) (b : I) (p : P) :
    ∃ T, Good p h T ∧ Tracks p h S b T := by
  obtain ⟨T,w⟩ := mix (p := p) h (fun q T => Good q h T ∧ Tracks q h S b T)
    (fun q _ => coh.local_level s bound b q)
  refine ⟨T,Good.dense ?_,?_⟩
  · intro q l
    obtain ⟨r,d,U,⟨z,e,g,_⟩,v⟩ := w q l
    exact ⟨r,d,(g.down e).change v.symm⟩
  intro a m u q l k
  apply Equal.dense
  intro r d
  obtain ⟨y,t,U,⟨z,e,_,f⟩,v⟩ := w r (d.trans l)
  exact ⟨y,t,(f a m u y e (t.trans (d.trans k))).trans (v.symm.cut (min_le_right _ _))⟩

theorem Coherent.lower (coh : Coherent S) (s : Resources P θ ρ)
    (reg : RegularHeight ρ) (sz : #S < ρ) (p : P) :
    ∃ c : Stage P θ ρ I, c.first = p ∧ ∀ a ∈ S, a.height < c.height ∧
      ∀ q ≤ a.first, ∀ d : q ≤ c.first, c.move q d ≤ a := by
  obtain ⟨j,g⟩ := reg.strict_bound sz (fun a => a.val.height)
  choose f valid same using fun b => coh.common_level s (h := j)
    (fun a m => (g ⟨a,m⟩).le) b p
  have small : #(⋃ a : S, a.val.support) < ρ :=
    (card_iUnion_lt_iff_forall_of_isRegular reg.reg sz).mpr (fun a => a.val.small)
  refine ⟨⟨p,j,_,small,f,fun b _ => valid b⟩,rfl,fun a m =>
    ⟨g ⟨a,m⟩,fun q l d => ⟨l,(g ⟨a,m⟩).le,fun _ v => mem_iUnion.mpr ⟨⟨a,m⟩,v⟩,?_⟩⟩⟩
  intro b u
  have e := same b a m u q d l
  rwa [min_eq_left (g ⟨a,m⟩).le] at e

end Stage
end Continuum.Preparation.Batch.Grove
end
