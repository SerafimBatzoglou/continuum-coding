import OmegaAD.Wide

noncomputable section
namespace OmegaAD.Selection.FilterBase
open Continuum Value Set Cardinal
variable {P X : Type} [Preorder P] {p q : P}
    {ρ : X → I} {g : X → P} {u : X → Value P}
    (B : FilterBase ρ g p)

theorem avoid (no : ∀ r ≤ q, ¬B.Big r u) : B.Big q (fun x => (u x)ᶜ) := by
  let W := fun x => (cone q)ᶜ ⊔ (u x)ᶜ
  have h : W ∈ B.F := by
    apply B.insert
    intro v m r k a
    by_cases c : Compatible r q
    · obtain ⟨s,d,e⟩ := c
      have t := no s e
      unfold Big at t
      push Not at t
      obtain ⟨i,l,z,w,b,f,y⟩ := t v m a
      by_cases n : ∃ t ≤ z, ((u i)ᶜ).atCond t
      · obtain ⟨t,o,j⟩ := n
        exact ⟨i,l,t,o.trans (w.trans d),o.trans b,Value.down _ o f,
          fun _ k' => ⟨_,le_rfl,Or.inr (Value.down _ k' j)⟩⟩
      · exact (y ((u i).regular fun t o => by
          obtain ⟨z',g',j|j⟩ := casesAt (u i) t
          · exact ⟨z',g',j⟩
          · exact (n ⟨z',g'.trans o,j⟩).elim)).elim
    · obtain ⟨i,l,s,d,e,x⟩ := B.good.wide v m r k a
      refine ⟨i,l,s,d,e,x,(imp_at ..).mpr ?_⟩
      intro t j h
      obtain ⟨z,b,f⟩ := h t le_rfl
      exact (c ⟨z,b.trans (j.trans d),f⟩).elim
  refine ⟨W,h,nat 0,?_⟩
  intro i _ r l _ z
  exact (imp_at ..).mp z r le_rfl (fun t k => ⟨t,le_rfl,k.trans l⟩)

theorem many {Y : Type} [Finite Y] (f : Y → X → Value P)
    (h : ∀ y, B.Big q (f y)) : B.Big q (fun i => ⨅ y, f y i) := by
  classical
  let _ := Fintype.ofFinite Y
  have step (s : Finset Y) : B.Big q (fun i => ⨅ y ∈ s, f y i) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⊤,B.good.top,nat 0,?_⟩
      simp
    | @insert y s _ ih =>
      obtain ⟨v,m,a,d⟩ := B.inter (h y) ih
      refine ⟨v,m,a,?_⟩
      intro i l r j b e
      have t := d i l r j b e
      apply (all_at ..).mpr
      intro z
      apply (all_at ..).mpr
      intro hz
      rcases Finset.mem_insert.mp hz with rfl|n
      · exact t.1
      · exact (all_at ..).mp ((all_at ..).mp t.2 z) n
  simpa using step Finset.univ

theorem late {Y : Type} [Finite Y] (f : Y → X → Value P) (k : q ≤ p)
    (no : ∀ y, ∀ r ≤ q, ¬B.Big r (f y)) (a : I) :
    ∃ i, a < ρ i ∧ ∃ r ≤ q, r ≤ g i ∧ ∀ y, ((f y i)ᶜ).atCond r := by
  obtain ⟨i,l,r,d,e,x⟩ := B.pick k (B.many (fun y i => (f y i)ᶜ)
    (fun y => B.avoid (no y))) a
  exact ⟨i,l,r,d,e,(all_at ..).mp x⟩

end OmegaAD.Selection.FilterBase
