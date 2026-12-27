import OmegaAD.Ordinary

/-! A local substitute for choosing a name for a uniform ultrafilter.
The maximal family is centered relative to persistent compatibility with
the varying base conditions. -/
noncomputable section
namespace OmegaAD.Selection
open Continuum Value Set Cardinal
variable {P X : Type} [Preorder P] {p q : P}
    {ρ : X → I} {g : X → P} {u v : X → Value P}

def Wide (ρ : X → I) (g : X → P) (p : P) (u : X → Value P) : Prop :=
  ∀ q ≤ p, ∀ a, ∃ i, a < ρ i ∧ ∃ r ≤ q, r ≤ g i ∧ (u i).atCond r

theorem cluster (cc : ChainCondition ℵ₁ P) (unb : ∀ a, ∃ i, a < ρ i) (g : X → P) :
    ∃ p, Wide ρ g p ⊤ := by
  let D := {q | ∃ a, ∀ i, Compatible q (g i) → ρ i ≤ a}
  by_contra! no
  have dense (p : P) : ∃ q ≤ p, q ∈ D := by
    have m := no p
    unfold Wide at m
    push Not at m
    obtain ⟨q,k,a,h⟩ := m
    exact ⟨q,k,a,fun i ⟨r,l,d⟩ => le_of_not_gt fun e => h i e r l d True.intro⟩
  obtain ⟨t,sub,anti,pred⟩ := antichain D
  choose a ha using fun q : t => sub q.property
  obtain ⟨b,e⟩ := smallBound (cc.thin anti) a
  obtain ⟨i,h⟩ := unb b
  obtain ⟨q,k,m⟩ := dense (g i)
  obtain ⟨z,hz,r,l,d⟩ := pred q m
  exact (h.trans_le (ha ⟨z,hz⟩ i ⟨r,d,l.trans k⟩)).not_ge (e ⟨z,hz⟩).le

structure Centered (ρ : X → I) (g : X → P) (p : P) (F : Set (X → Value P)) : Prop where
  top : ⊤ ∈ F
  meet : ∀ u ∈ F, ∀ v ∈ F, u ⊓ v ∈ F
  wide : ∀ u ∈ F, Wide ρ g p u

structure FilterBase (ρ : X → I) (g : X → P) (p : P) where
  F : Set (X → Value P)
  good : Centered ρ g p F
  maximal : ∀ G, F ⊆ G → Centered ρ g p G → G ⊆ F

theorem maximal_exists (h : Wide ρ g p ⊤) : Nonempty (FilterBase ρ g p) := by
  let U := {F | Centered ρ g p F}
  have upper (c : Set (Set (X → Value P))) (hc : c ⊆ U) (chain : IsChain (· ⊆ ·) c) :
      ∃ t ∈ U, ∀ a ∈ c, a ⊆ t := by
    rcases c.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨{⊤},⟨rfl,by rintro _ rfl _ rfl; simp,by rintro _ rfl; exact h⟩,by simp⟩
    refine ⟨⋃₀ c,⟨mem_sUnion.mpr ⟨x,hx,(hc hx).top⟩,?_,?_⟩,
      fun _ hu => subset_sUnion_of_mem hu⟩
    · intro u hu v hv
      obtain ⟨a,ha,ua⟩ := mem_sUnion.mp hu
      obtain ⟨b,hb,vb⟩ := mem_sUnion.mp hv
      obtain ⟨d,hd,ad,bd⟩ := chain.directedOn a ha b hb
      exact mem_sUnion.mpr ⟨d,hd,(hc hd).meet u (ad ua) v (bd vb)⟩
    · intro u hu
      obtain ⟨a,ha,ua⟩ := mem_sUnion.mp hu
      exact (hc ha).wide u ua
  obtain ⟨F,k,m⟩ := zorn_subset U upper
  exact ⟨F,k,fun _ l a => m a l⟩

namespace FilterBase
variable (B : FilterBase ρ g p)

theorem insert (ok : ∀ v ∈ B.F, Wide ρ g p (v ⊓ u)) : u ∈ B.F := by
  let G := {a | a ∈ B.F ∨ ∃ b ∈ B.F, a = b ⊓ u}
  apply B.maximal G (fun _ h => Or.inl h)
  · refine ⟨Or.inl B.good.top,?_,?_⟩
    · rintro a (ha | ⟨b,hb,rfl⟩) c (hc | ⟨d,hd,rfl⟩)
      · exact Or.inl (B.good.meet a ha c hc)
      · exact Or.inr ⟨_,B.good.meet a ha d hd,(inf_assoc ..).symm⟩
      · exact Or.inr ⟨_,B.good.meet b hb c hc,inf_right_comm ..⟩
      · exact Or.inr ⟨_,B.good.meet b hb d hd,by
          rw [inf_inf_inf_comm,inf_idem]⟩
    · rintro a (ha | ⟨b,hb,rfl⟩)
      · exact B.good.wide _ ha
      · exact ok _ hb
  · exact Or.inr ⟨⊤,B.good.top,(top_inf_eq _).symm⟩

def Big (q : P) (u : X → Value P) : Prop :=
  ∃ v ∈ B.F, ∃ a, ∀ i, a < ρ i → ∀ r ≤ q, r ≤ g i → (v i).atCond r → (u i).atCond r

theorem down {r : P} (h : B.Big r u) (k : q ≤ r) : B.Big q u := by
  obtain ⟨v,m,a,t⟩ := h
  exact ⟨v,m,a,fun i e r l => t i e r (l.trans k)⟩

theorem inter (h : B.Big q u) (k : B.Big q v) : B.Big q (u ⊓ v) := by
  obtain ⟨x,m,a,t⟩ := h
  obtain ⟨y,n,b,s⟩ := k
  refine ⟨_,B.good.meet x m y n,max a b,?_⟩
  intro i l r d g z
  exact ⟨t i (max_lt_iff.mp l).1 r d g z.1,s i (max_lt_iff.mp l).2 r d g z.2⟩

theorem pick (k : q ≤ p) (h : B.Big q u) (a : I) :
    ∃ i, a < ρ i ∧ ∃ r ≤ q, r ≤ g i ∧ (u i).atCond r := by
  obtain ⟨v,m,b,t⟩ := h
  obtain ⟨i,l,r,d,z,w⟩ := B.good.wide _ m q k (max a b)
  exact ⟨i,(max_lt_iff.mp l).1,r,d,z,t i (max_lt_iff.mp l).2 r d z w⟩

end FilterBase
end OmegaAD.Selection
