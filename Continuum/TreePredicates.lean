import Continuum.TreeTableOrder
import Continuum.WitnessUnion

/-! # The three ordinal predicates of a family of named stem trees -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {x y : Points i} {N : Stem (base i) → Value P}

def encoded (A : Arithmetic θ (base i)) (N : Stem (base i) → Value P) :=
  Function.extend A.code N (fun _ => ⊥)

theorem encoded_at (A : Arithmetic θ (base i)) :
    (encoded A N x).atCond p ↔ ∃ s, A.code s = x ∧ (N s).atCond p := by
  constructor
  · intro h
    by_cases m : ∃ s, A.code s = x
    · obtain ⟨s,rfl⟩ := m
      exact ⟨s,rfl,by rwa [encoded,A.code.injective.extend_apply] at h⟩
    · rw [encoded,Function.extend_apply' _ _ _ m] at h
      exact False.elim h
  · rintro ⟨s,rfl,h⟩
    rwa [encoded,A.code.injective.extend_apply]

def relation (A : Arithmetic θ (base i)) (N : Stem (base i) → Value P) : FiniteHeight.Tower.Eval.Bits i P :=
  ![fun x y => encoded A N x ⊓ Value.const P (Index.rank y = 0),
    fun x y => encoded A N x ⊓ (encoded A N y ⊓
      Value.const P (∃ s t, A.code s = x ∧ A.code t = y ∧ s.ht < t.ht ∧ t ≤ s)),
    fun x y => encoded A N x ⊓ Value.const P (∃ s, A.code s = x ∧ s.ht = y)]

theorem level_at (A : Arithmetic θ (base i)) :
    (relation A N 2 x y).atCond p ↔ ∃ s, (N s).atCond p ∧ s.ht = y ∧ A.code s = x := by
  constructor
  · rintro ⟨m,s,rfl,e⟩
    obtain ⟨t,d,u⟩ := (encoded_at A).mp m
    obtain rfl := A.code.injective d
    exact ⟨_,u,e,rfl⟩
  · rintro ⟨s,m,e,rfl⟩
    exact ⟨(encoded_at A).mpr ⟨s,rfl,m⟩,s,rfl,e⟩

theorem pred_at (A : Arithmetic θ (base i)) :
    (relation A N 1 x y).atCond p ↔ ∃ s t, (N s).atCond p ∧ (N t).atCond p ∧
      A.code s = x ∧ A.code t = y ∧ s.ht < t.ht ∧ t ≤ s := by
  constructor
  · rintro ⟨m,n,s,t,rfl,rfl,l,k⟩
    obtain ⟨u,d,a⟩ := (encoded_at A).mp m
    obtain ⟨v,e,b⟩ := (encoded_at A).mp n
    obtain rfl := A.code.injective d
    obtain rfl := A.code.injective e
    exact ⟨_,_,a,b,rfl,rfl,l,k⟩
  · rintro ⟨s,t,a,b,rfl,rfl,l,k⟩
    exact ⟨(encoded_at A).mpr ⟨_,rfl,a⟩,(encoded_at A).mpr ⟨_,rfl,b⟩,s,t,rfl,rfl,l,k⟩

theorem relation_lift (π : Projection R P) (A : Arithmetic θ (base i))
    (N : Stem (base i) → Value P) (k x y) :
    relation A (fun s => pull π (N s)) k x y = pull π (relation A N k x y) := by
  apply Value.ext
  intro r
  change _ ↔ (relation A N k x y).atCond (π.proj r)
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · change (_ ⊓ Value.const R (Index.rank y = 0) : Value R).atCond r ↔
      (_ ⊓ Value.const P (Index.rank y = 0) : Value P).atCond (π.proj r)
    rw [inf_at,inf_at,encoded_at,encoded_at]
    rfl
  · rw [pred_at,pred_at]
    rfl
  · rw [level_at,level_at]
    rfl

end Continuum.Preparation
end
