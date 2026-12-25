import Continuum.AdjustedRecipes

/-! # Preserving unboundedly many separated recipes under thinning by continuum many keys -/

noncomputable section
namespace Continuum.Preparation.Batch.Arrays
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Prescribe SmallName Test
open BooleanTest.Game (left_at right_at pick_at)
variable {P R V I J X Y : Type} [Preorder P] [Preorder R] {p q : P}
    {ρ : Projection R P} {m : ℕ} {L : LabelsAt P V}

open Exclusion

open Function Sealing
variable {s : I → Set V} {idx : I → Domain} {a : I → P} {root : Set V}

abbrev Wide (P : Type) [Preorder P] := Pools P (height 1) (width 1) (height 2)

def Rich (s : I → Set V) (idx : I → Domain) (a : I → P) (root : Set V) (p : P) :=
  Room (width 1) s idx (fun i q => q ≤ a i) root p

theorem Rich.project (h : Rich s idx a root p) (π : Projection P R) :
    Rich s idx (π.proj ∘ a) root (π.proj p) := by
  intro q l b U z
  obtain ⟨t,k,w⟩ := π.lift _ _ l
  obtain ⟨v,d,i,e,g,m,f⟩ := h t k b U z
  exact ⟨_,(π.mono d).trans w,i,π.mono e,g,m,f⟩

theorem Rich.chooseKey (h : Rich s idx a root p) (A : Wide P)
    (key : I → X) (small : #X ≤ width 1) :
    ∃ q ≤ p, ∃ (J : Type) (e : J ↪ I) (x : X),
      Rich (s ∘ e) (idx ∘ e) (a ∘ e) root q ∧
        ∀ j, key (e j) = x ∧ root ⊆ s (e j) := by
  obtain ⟨q,l,x,r⟩ := A.thin h (fun _ _ _ k u => k.trans u) key small
  let T := {i | key i = x ∧ root ⊆ s i}
  refine ⟨q,l,T,Function.Embedding.subtype _,x,?_,fun j => j.property⟩
  intro o k b U z
  obtain ⟨t,d,i,⟨g,w⟩,v,u,y⟩ := r o k b U z
  exact ⟨t,d,⟨i,w,u⟩,g,v,u,y⟩

theorem Rich.one (h : Rich s idx a root p) : ∃ i, root ⊆ s i := by
  obtain ⟨b⟩ := Index.nonempty (height_reg 1).unct.le
  obtain ⟨_,_,i,_,_,u,_⟩ := h _ le_rfl b ∅ (by simp)
  exact ⟨i,u⟩

theorem Rich.extend (h : Rich s idx a root p) (F : I → P → X → Prop)
    (dense : ∀ i q, q ≤ a i → ∃ r ≤ q, ∃ x, F i r x) :
    ∃ (J : Type) (g : J → I) (b : J → P) (x : J → X),
      Rich (s ∘ g) (idx ∘ g) b root p ∧ ∀ j, b j ≤ a (g j) ∧ F (g j) (b j) (x j) := by
  let U := {w : I × P × X // w.2.1 ≤ a w.1 ∧ F w.1 w.2.1 w.2.2}
  refine ⟨U,fun w => w.val.1,fun w => w.val.2.1,fun w => w.val.2.2,?_,fun w => w.property⟩
  intro q l m B z
  obtain ⟨r,k,i,e,u,v,w⟩ := h q l m B z
  obtain ⟨t,d,x,f⟩ := dense i r e
  exact ⟨t,d.trans k,⟨(i,t,x),d.trans e,f⟩,le_rfl,u,v,w⟩

theorem Rich.layout (h : Rich s idx a root p) (A : Wide P)

    (t : I → Set X) (sm : ∀ i, (t i).Countable) (u : X → V)
    (agree : ∀ i, t i = u ⁻¹' s i) :
    ∃ q ≤ p, ∃ (J : Type) (g : J ↪ I) (c : Layout J X),
      Rich (s ∘ g) (idx ∘ g) (a ∘ g) root q ∧ c.Fits (t ∘ g) (u ⁻¹' root) := by
  let r := u ⁻¹' root
  let d (i : I) := t i \ r
  have num (i : I) : ∃ e : d i → ℕ, Injective e := by
    let _ := ((sm i).mono (show d i ⊆ t i from sdiff_subset)).to_subtype
    exact Countable.exists_injective_nat _
  choose e inj using num
  obtain ⟨q,k,J,g,l,b,v⟩ := h.chooseKey A (fun i => range (e i)) (by rw [mk_set,mk_nat]; exact le_rfl)
  have inc (j) : r ⊆ t (g j) := by
    rw [agree]
    exact preimage_mono (v j).2
  let z (j : J) : l ≃ d (g j) := (Equiv.cast
    (congrArg (fun w : Set ℕ => ↥w) (v j).1.symm)).trans (Equiv.ofInjective _ (inj _)).symm
  let m (j : J) : r ⊕ l → X := Sum.elim Subtype.val (fun y => (z j y).val)
  have hi (j) : Injective (m j) := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact ((z j y).property.2 ((show x.val = (z j y).val from h) ▸ x.property)).elim
    · exact ((z j x).property.2 ((show y.val = (z j x).val from h.symm) ▸ y.property)).elim
    · exact congrArg Sum.inr ((z j).injective (Subtype.ext h))
  obtain ⟨j,_⟩ := b.one
  let c : Layout J X := ⟨r,l,((sm _).mono (inc j)).to_subtype,inferInstance,
    fun i => ⟨m i,hi i⟩,fun _ _ _ => rfl⟩
  refine ⟨q,k,J,g,c,b,?_,fun i y => (z i y).property.2⟩
  intro i
  ext x
  constructor
  · rintro ⟨y|y,rfl⟩
    · exact inc i y.property
    · exact (z i y).property.1
  · intro hx
    by_cases d' : x ∈ r
    · exact ⟨.inl ⟨x,d'⟩,rfl⟩
    · let w : d (g i) := ⟨x,hx,d'⟩
      exact ⟨.inr ((z i).symm w),congrArg Subtype.val ((z i).apply_symm_apply w)⟩


theorem Rich.layouts {n : I → Recipe (Raw V X Y)} {r : Set (Sites V X Y)}
    (h : Rich (sites ∘ n) idx a r p) (A : Wide P)

    (small : ∀ i, (n i).Countable) :
    ∃ q ≤ p, ∃ (J : Type) (e : J ↪ I) (d : Layouts J V X Y) (u : Recipe d.RawAt),
      Rich (sites ∘ n ∘ e) (idx ∘ e) (a ∘ e) r q ∧
      d.Fits (n ∘ e) r ∧ ∀ i, d.expand i u = n (e i) := by
  have sm (i) : (sites (n i)).Countable := sites_count (small i)
  have v (i) : (vertices (n i)).Countable := by
    rw [← left_site]
    exact (sm i).preimage Sum.inl_injective
  have x (i) : (coords (n i)).Countable := by
    rw [← mid_site]
    exact (sm i).preimage (Sum.inr_injective.comp Sum.inl_injective)
  have y (i) : (stages (n i)).Countable := by
    rw [← right_site]
    exact (sm i).preimage (Sum.inr_injective.comp Sum.inr_injective)
  obtain ⟨o,l,J,g,c,h₁,b₁⟩ := h.layout A (vertices ∘ n) v Sum.inl
    (fun i => (left_site _).symm)
  obtain ⟨t,k,K,e,b,h₂,b₂⟩ := h₁.layout A (coords ∘ n ∘ g) (fun _ => x _) atX
    (fun i => (mid_site _).symm)
  obtain ⟨w,m,H,j,z,h₃,b₃⟩ := h₂.layout A (stages ∘ n ∘ g ∘ e) (fun _ => y _) atY
    (fun i => (right_site _).symm)
  let y := (j.trans e).trans g
  let d : Layouts H V X Y := ⟨c.sub (j.trans e),b.sub j,z⟩
  have cover : d.Fits (n ∘ y) r := ⟨b₁.sub (j.trans e),b₂.sub j,b₃⟩
  have size : #(Recipe d.RawAt) ≤ width 1 := by
    unfold Recipe
    rw [mk_set]; change _ ≤ 2 ^ ℵ₀
    exact power_le_power_left two_ne_zero mk_le_aleph0
  obtain ⟨q,v,Z,i,u,h₄,fix⟩ := h₃.chooseKey A (fun x => d.number x (n (y x))) size
  refine ⟨q,v.trans (m.trans (k.trans l)),Z,i.trans y,d.sub i,u,h₄,cover.sub i,?_⟩
  intro a
  exact (congrArg (d.expand (i a)) (fix a).1.symm).trans (cover.recover (i a))
end Continuum.Preparation.Batch.Arrays
end
