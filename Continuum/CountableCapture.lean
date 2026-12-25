import Continuum.RelativeNames

/-! # Countably many dense requirements have countably many possible witnesses locally -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName
variable {P R V I J : Type} [Preorder P] [Preorder R] {p q : P}
    {π : Projection R P}

/-- Witnesses may be chosen differently across the second generic. -/
def Captures (P : Type) [Preorder P] : Prop :=
  ∀ (I J : Type) [Countable I], ∀ p : P, ∀ D : I → J → P → Prop,
    (∀ i s, s ≤ p → ∃ t ≤ s, ∃ j, D i j t) →
    (∀ i j s t, t ≤ s → D i j s → D i j t) →
    ∃ q ≤ p, ∃ T : Set J, T.Countable ∧
      ∀ i s, s ≤ q → ∃ t ≤ s, ∃ j ∈ T, D i j t

theorem captures_closed (cl : ShortClosed ℵ₁ P) : Captures P := by
  intro I J _ p D many down
  obtain ⟨q,l,h⟩ := Preparation.Batch.together regular_mu cl
    (mk_le_aleph0.trans_lt aleph0_lt_aleph_one) p (fun i s => ∃ j, D i j s) many
    (fun i s t k e => e.imp fun j => down i j s t k)
  choose j hj using h
  exact ⟨q,l,range j,countable_range _,fun i s k =>
    ⟨s,le_rfl,j i,mem_range_self _,down _ _ _ _ k (hj i)⟩⟩

theorem captures_quotient (cl : ShortClosed ℵ₁ P)
    (rel : π.QuotientCC ℵ₁) : Captures R := by
  intro I J _ x D many down
  let d (i : I) := {r : R | ∃ j, D i j r}
  choose A sub anti pred using fun i => antichain (d i)
  let E (i : I) (s : P) := ∃ S : Set R, S ⊆ A i ∧ S.Countable ∧
    ∀ r ∈ A i, Compatible s (π.proj r) → r ∈ S
  have dense (i : I) (s : P) (_ : s ≤ π.proj x) : ∃ t ≤ s, E i t := by
    obtain ⟨t,l,U,a,b,_,h⟩ := local_antichain cl rel (anti i) s
    exact ⟨t,l,U,a,b,h⟩
  obtain ⟨p,l,h⟩ := Preparation.Batch.together regular_mu cl
    (mk_le_aleph0.trans_lt aleph0_lt_aleph_one) (π.proj x) E dense (by
      rintro i s t k ⟨U,a,b,g⟩
      exact ⟨U,a,b,fun r m ⟨z,u,v⟩ => g r m ⟨z,u.trans k,v⟩⟩)
  choose S le sm hit using h
  choose w hw using fun i (r : S i) => (show ∃ j, D i j r.val from sub i (le i r.property))
  have count (i : I) : (range (w i)).Countable := by
    let _ := (sm i).to_subtype
    exact countable_range _
  obtain ⟨y,k,e⟩ := π.lift x p l
  refine ⟨y,k,⋃ i, range (w i),countable_iUnion count,?_⟩
  intro i s sy
  obtain ⟨t,b,m⟩ := many i s (sy.trans k)
  obtain ⟨r,hr,u,a,c⟩ := pred i t m
  have g := hit i r hr ⟨π.proj u,(π.mono (a.trans (b.trans sy))).trans e,π.mono c⟩
  exact ⟨u,a.trans b,w i ⟨r,g⟩,mem_iUnion.mpr ⟨i,mem_range_self _⟩,down _ _ _ _ c (hw _ _)⟩

end Continuum.Iteration.Prescribe
end
