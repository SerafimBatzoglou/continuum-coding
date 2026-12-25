import Continuum.PathChoices

/-! # Ground bounds for the possible heights of short lists of requests -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

def Bounded (θ : Cardinal.{0}) (P : Type) [Preorder P] :=
  ∀ {I J : Type}, #I < θ → ∀ F : I → J → Value P,
    (∀ i x y p, (F i x).atCond p → (F i y).atCond p → x = y) →
    ∀ p, ∃ q ≤ p, ∃ S : Set J, #S < θ ∧
      ∀ r ≤ q, ∀ i j, (F i j).atCond r → j ∈ S

theorem finite_bounded : Bounded ℵ₀ P := by
  intro I J small F one p
  have fin := lt_aleph0_iff_finite.mp small
  have step (s : Set I) (h : s.Finite) : ∃ q ≤ p, ∃ S : Set J, S.Finite ∧
      ∀ r ≤ q, ∀ i ∈ s, ∀ j, (F i j).atCond r → j ∈ S := by
    induction s, h using Set.Finite.induction_on with
    | empty => exact ⟨p,le_rfl,∅,finite_empty,by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨q,l,S,f,m⟩ := ih
      by_cases e : ∃ r ≤ q, ∃ j, (F i j).atCond r
      · obtain ⟨r,d,j,g⟩ := e
        refine ⟨r,d.trans l,insert j S,f.insert _,?_⟩
        rintro v k a (rfl|u) b w
        · exact Or.inl (one _ _ _ v w (Value.down _ k g))
        exact Or.inr (m v (k.trans d) a u b w)
      refine ⟨q,l,S,f,?_⟩
      rintro v k a (rfl|u) b w
      · exact False.elim (e ⟨v,k,b,w⟩)
      exact m v k a u b w
  obtain ⟨q,l,S,f,m⟩ := step univ (finite_univ)
  exact ⟨q,l,S,lt_aleph0_iff_set_finite.mpr f,fun r d i => m r d i (mem_univ _)⟩

theorem bound_succ (inf : ℵ₀ ≤ θ) (coll : CollectsAt θ P) : Bounded (Order.succ θ) P := by
  intro I J small F one p
  let A i := {q | ∃ j, (F i j).atCond q}
  obtain ⟨q,l,T,sub,sz,e⟩ := coll.select inf (Order.lt_succ_iff.mp small) A p
  choose f hf using fun i : Σ i, ↥(T i) => sub i.1 i.2.property
  refine ⟨q,l,range f,(mk_range_le.trans sz).trans_lt (Order.lt_succ _),?_⟩
  intro r d i j m
  obtain ⟨v,t,u,g,b⟩ := e i r d ⟨j,m⟩
  let k : Σ i, ↥(T i) := ⟨i,v,t⟩
  exact ⟨k,one i (f k) j u (Value.down _ b (hf k)) (Value.down _ g m)⟩

structure Resources (P : Type) [Preorder P] (θ ρ : Cardinal.{0}) : Prop where
  inf : ℵ₀ ≤ θ
  cover : ∀ i : Index ρ, Nonempty (Hits P θ (Iio i))
  maps : ∀ {I : Type}, #I < θ → ListsMaps P I (Index θ) θ
  bounded : Bounded θ P

theorem adjusted {n m : ℕ} (it : Iterated n P) (le : m ≤ n) :
    Resources P (height m) (height (m+1)) := by
  refine ⟨?_,fun i => it.data.collapsed m le _ (Order.lt_succ_iff.mp (Index.small i)),
    fun sz => it.data.short_maps le sz,?_⟩
  · cases m
    · exact le_rfl
    exact (height_reg _).unct.le
  · cases m with
    | zero => exact finite_bounded
    | succ m => exact bound_succ (infinite m) (it.collect m)

end Continuum.Preparation.Batch.Grove
end
