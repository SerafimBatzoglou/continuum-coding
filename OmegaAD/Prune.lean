import OmegaAD.SpecSize
import OmegaAD.PairSelection

/-! Work with a ground relation of observations at possibly different
auxiliary conditions. Stability at a height decides the retained level
and bounds every exceptional observation uniformly. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum Cardinal OmegaAD.Selection OmegaAD.Tree Set
variable {R : Type} [Preorder R] {T : Ground} {r s : R} {a b : I}

def Joint (R : Type) [Preorder R] : Prop :=
  ∀ (X : Type) [Countable X] (D : X → R → Prop),
  (∀ x r, ∃ s ≤ r, D x s) → (∀ x r s, s ≤ r → D x r → D x s) →
  ∀ r, ∃ s ≤ r, ∀ x, D x s

structure Aux (T : Ground) (R : Type) [Preorder R] : Prop where
  cc : ChainCondition ℵ₁ R
  joint : Joint R
  sparse : Sparse (T.name R)

structure Sample (T : Ground) (R : Type) [Preorder R] where
  X : Type
  level : X → I
  word : X → Word ℕ
  side : X → R
  legal : ∀ i, (word i).Legal (level i)

namespace Sample
variable (D : Sample T R)

def cut (a : I) (i : D.X) := Word.map (T.anc a (D.level i)) (D.word i)

def seen (a : I) (r : R) : Req ℕ := {w | ∀ s ≤ r, ∀ b, ∃ i, b < D.level i ∧
  Compatible s (D.side i) ∧ D.cut a i = w}

theorem more (k : s ≤ r) : D.seen a r ⊆ D.seen a s :=
  fun _ h t l => h t (l.trans k)

def Stable (a : I) (r : R) : Prop :=
  ∃ b, ∀ i, b < D.level i → Compatible r (D.side i) → D.cut a i ∈ D.seen a r

theorem exact_level (h : D.Stable a r) (k : s ≤ r) : D.seen a s = D.seen a r := by
  obtain ⟨b,m⟩ := h
  apply Subset.antisymm _ (D.more k)
  intro w n
  obtain ⟨i,l,⟨z,e,f⟩,rfl⟩ := n s le_rfl b
  exact m i l ⟨z,e.trans k,f⟩

theorem stable_down (h : D.Stable a r) (k : s ≤ r) : D.Stable a s := by
  obtain ⟨b,m⟩ := h
  exact ⟨b,fun i l ⟨z,e,f⟩ => D.more k (m i l ⟨z,e.trans k,f⟩)⟩

theorem decide (j : Joint R) (a : I) (r : R) : ∃ s ≤ r, D.Stable a s := by
  let C (w : Word ℕ) (s : R) := w ∈ D.seen a s ∨
    ∃ b, ∀ i, b < D.level i → Compatible s (D.side i) → D.cut a i ≠ w
  have dense (w : Word ℕ) (s : R) : ∃ t ≤ s, C w t := by
    by_cases h : w ∈ D.seen a s
    · exact ⟨s,le_rfl,Or.inl h⟩
    change ¬∀ t ≤ s, ∀ b, ∃ i, b < D.level i ∧ Compatible t (D.side i) ∧ D.cut a i = w at h
    push Not at h
    obtain ⟨t,l,b,d⟩ := h
    exact ⟨t,l,Or.inr ⟨b,d⟩⟩
  have persist (w : Word ℕ) (s t : R) (l : t ≤ s) : C w s → C w t := by
    rintro (m|⟨b,m⟩)
    · exact Or.inl (D.more l m)
    · exact Or.inr ⟨b,fun i e ⟨z,u,v⟩ => m i e ⟨z,u.trans l,v⟩⟩
  obtain ⟨t,l,e⟩ := j _ C dense persist r
  have bound (w : Word ℕ) : ∃ b, ∀ i, b < D.level i → Compatible t (D.side i) →
      D.cut a i = w → w ∈ D.seen a t := by
    rcases e w with h|⟨b,h⟩
    · exact ⟨nat 0,fun _ _ _ _ => h⟩
    · exact ⟨b,fun i k c d => (h i k c d).elim⟩
  choose f hf using bound
  obtain ⟨b,m⟩ := smallBound (mk_le_aleph0.trans_lt aleph0_lt_aleph_one) f
  exact ⟨t,l,b,fun i k c => hf _ i ((m _).trans k) c rfl⟩

theorem projects (ha : D.Stable a r) (hb : D.Stable b r) (k : a ≤ b) :
    Word.map (T.anc a b) '' D.seen b r = D.seen a r := by
  obtain ⟨x,e⟩ := ha
  obtain ⟨y,f⟩ := hb
  apply Subset.antisymm
  · rintro _ ⟨w,g,rfl⟩
    obtain ⟨i,h,c,rfl⟩ := g _ le_rfl (max b x)
    rw [cut,Word.project k (max_lt_iff.mp h).1.le (D.legal i)]
    exact e i (max_lt_iff.mp h).2 c
  · intro w g
    obtain ⟨i,h,c,rfl⟩ := g _ le_rfl (max b y)
    exact ⟨_,f i (max_lt_iff.mp h).2 c,Word.project k (max_lt_iff.mp h).1.le (D.legal i)⟩

end Sample
end OmegaAD.Spec
