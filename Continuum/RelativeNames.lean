import Continuum.ProductReading
import Continuum.QuotientBounds

/-! # Reading antichains on a cone of the first forcing -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation Exclusion
variable {X Y : Type} [Preorder R] {π : Projection R P}

/-- No point outside a countable part of the antichain can survive in
the quotient below the selected first-stage condition. -/
theorem local_antichain (cl : ShortClosed ℵ₁ P)
    (rel : π.QuotientCC ℵ₁) (anti : S.Pairwise Incompatible) (p : P) :
    ∃ q ≤ p, ∃ t ⊆ S, t.Countable ∧ (∀ x ∈ t, q ≤ π.proj x) ∧
      ∀ x ∈ S, Compatible q (π.proj x) → x ∈ t := by
  obtain ⟨b,l,t,sm,within⟩ := few_labels regular_mu cl rel id
    (fun x : S => x.val) p (fun x q => q ≤ π.proj x.val) (fun _ _ h => h)
    (fun x y _ _ _ _ _ _ z u v _ _ _ _ => Subtype.ext
      (by_contra fun ne => anti x.property y.property ne ⟨z,u,v⟩))
  let U := ↥t
  have count : Countable U := mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp (sm.trans_eq succ_aleph0.symm))
  let d (x : U) (q : P) := q ≤ π.proj x.val.val ∨ ¬ Compatible q (π.proj x.val.val)
  obtain ⟨q,a,h⟩ := Batch.together regular_mu cl sm b d (by
    intro x r _
    by_cases c : Compatible r (π.proj x.val.val)
    · obtain ⟨s,u,v⟩ := c
      exact ⟨s,u,Or.inl v⟩
    · exact ⟨r,le_rfl,Or.inr c⟩) (by
    intro x r s k m
    exact m.imp (k.trans ·) fun n ⟨z,u,v⟩ => n ⟨z,u.trans k,v⟩)
  let g (x : U) := x.val.val
  refine ⟨q,a.trans l,g '' {x | q ≤ π.proj (g x)},?_,
    (Set.to_countable _).image _,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.val.property
  · rintro _ ⟨x,m,rfl⟩
    exact m
  · rintro x hx ⟨r,m,n⟩
    have v : (⟨x,hx⟩ : S) ∈ t := within _ (m.trans a) ⟨x,hx⟩ n
    exact ⟨⟨⟨x,hx⟩,v⟩,(h _).resolve_right (not_not.mpr ⟨r,m,n⟩),rfl⟩


def BelowFirst (π : Projection R P) (p : P) (x y : Value R) :=
  ∀ r, π.proj r ≤ p → (x.atCond r ↔ y.atCond r)

theorem BelowFirst.down {x y : Value R} (h : BelowFirst π p x y) (l : q ≤ p) :
    BelowFirst π q x y := fun _ k => h _ (k.trans l)

theorem BelowFirst.eq {x y : Value R} (h : BelowFirst π p x y) :
    pull π (cone p) ⊓ x = pull π (cone p) ⊓ y := by
  have forward (v w : Value R) (k : BelowFirst π p v w) :
      pull π (cone p) ⊓ v ≤ pull π (cone p) ⊓ w := by
    intro r m
    refine ⟨m.1,Value.regular _ ?_⟩
    intro s l
    obtain ⟨u,d,g⟩ := m.1 _ (π.mono l)
    obtain ⟨t,a,b⟩ := π.lift s u d
    exact ⟨t,a,(k t (b.trans g)).mp (v.down (a.trans l) m.2)⟩
  exact le_antisymm (forward _ _ h) (forward _ _ (fun _ l => (h _ l).symm))

theorem local_cover (cl : ShortClosed ℵ₁ P)
    (rel : π.QuotientCC ℵ₁) (x : Value R) (p : P) :
    ∃ q ≤ p, ∃ t : Set R, t.Countable ∧ (∀ r ∈ t, q ≤ π.proj r) ∧
      BelowFirst π q x (⨆ r : t, cone r.val) := by
  obtain ⟨u,sub,anti,pred⟩ := antichain {r | x.atCond r}
  obtain ⟨q,l,t,d,sm,below,all⟩ := local_antichain cl rel anti p
  refine ⟨q,l,t,sm,below,fun r k => ⟨?_,?_⟩⟩
  · intro h
    apply (some_at ..).mpr
    intro s m
    obtain ⟨v,hv,w,e,f⟩ := pred s (x.down m h)
    have g : v ∈ t := all _ hv ⟨π.proj w, (π.mono (e.trans m)).trans k, π.mono f⟩
    exact ⟨w,e,⟨v,g⟩,fun _ a => ⟨_,le_rfl,a.trans f⟩⟩
  · have le : (⨆ r : t, cone r.val) ≤ x :=
      iSup_le fun a => le_cone.mpr (sub (d a.property))
    exact le r


end Continuum.Iteration.Prescribe
end
