module

public import Continuum.ProductCriterion
public import Continuum.IterationPrefix

/-! # The quotient chain condition for an arbitrary projection -/

@[expose] public section
noncomputable section
namespace Continuum.Projection
open Cardinal Set Value

variable {ρ : Cardinal.{0}} {P R : Type} [Preorder P] [Preorder R] (π : Projection R P)

/-- The quotient consists of r whose projection lies in the generic.
Use partial antichains, with incompatibility tested *in the quotient*. -/
def QuotientCC (ρ : Cardinal.{0}) : Prop :=
  ∀ p : P, ∀ X : Index ρ → R → Value P,
    (∀ q ≤ p, ∀ i x, (X i x).atCond q → (cone (π.proj x)).atCond q) →
    (∀ q ≤ p, ∀ i j, i ≠ j → ∀ x y, (X i x).atCond q → (X j y).atCond q →
      ∀ z ≤ x, z ≤ y → ¬ (cone (π.proj z)).atCond q) →
    ∃ q ≤ p, ∃ a, ∀ r ≤ q, ∀ i x, (X i x).atCond r → i < a

theorem quotient (reg : RegularHeight ρ) (cc : ChainCondition ρ R) :
    π.QuotientCC ρ := by
  intro p X valid bad
  let s := {i | ∃ x q, q ≤ p ∧ (X i x).atCond q}
  choose x q l h using fun i : s => i.property
  have refine (i : s) : ∃ z ≤ x i, π.proj z ≤ q i := by
    obtain ⟨r,u,v⟩ := valid _ (l i) _ _ (h i) _ le_rfl
    obtain ⟨z,a,b⟩ := π.lift _ _ v
    exact ⟨z,a,b.trans u⟩
  choose z a b using refine
  have small : #s < ρ := by
    by_contra! big
    obtain ⟨i,j,ne,w,u,v⟩ := cc.many z big
    have k := (π.mono u).trans (b i)
    have d := (π.mono v).trans (b j)
    exact bad _ (k.trans (l i)) _ _ (fun e => ne (Subtype.ext e)) _ _
      (Value.down _ k (h i)) (Value.down _ d (h j)) w (u.trans (a i)) (v.trans (a j))
      (fun r le => ⟨r,le_rfl,le⟩)
  obtain ⟨k,d⟩ := reg.strict_bound small Subtype.val
  exact ⟨p,le_rfl,k,fun r u i y m => d ⟨i,y,r,u,m⟩⟩

theorem quotient_iff (reg : RegularHeight ρ) (cc : ChainCondition ρ P) :
    π.QuotientCC ρ ↔ ChainCondition ρ R := by
  refine ⟨?_,π.quotient reg⟩
  intro h f
  by_contra! no
  let X (i : Index ρ) (x : R) := cone (π.proj x) ⊓ Value.const P (x = f i)
  let D (q : P) (a : Index ρ) := ∀ i, Compatible q (π.proj (f i)) → i < a
  have ex (p : P) : ∃ q ≤ p, ∃ a, D q a := by
    obtain ⟨q,l,a,b⟩ := h p X (fun _ _ _ _ m => m.1) (by
      intro q _ i j ne x y u v z k d _
      exact no i j ne ⟨z,k.trans (show x = f i from u.2).le,d.trans (show y = f j from v.2).le⟩)
    refine ⟨q,l,a,?_⟩
    rintro i ⟨r,u,v⟩
    exact b r u i (f i) ⟨fun s k => ⟨s,le_rfl,k.trans v⟩,rfl⟩
  obtain ⟨t,sub,anti,pred⟩ := antichain {q | ∃ a, D q a}
  choose a ha using fun q : t => sub q.property
  obtain ⟨i,lt⟩ := reg.strict_bound (cc.thin anti) a
  obtain ⟨r,l,m⟩ := ex (π.proj (f i))
  obtain ⟨q,hq,z,k,n⟩ := pred r m
  exact (lt ⟨q,hq⟩).asymm (ha ⟨q,hq⟩ i ⟨z,n,k.trans l⟩)

end Continuum.Projection
end
