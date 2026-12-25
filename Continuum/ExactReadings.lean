module

public import Continuum.TwoLevels

/-! # Exactness with separate Boolean readings at each level -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

open Cardinal Exclusion
variable {S : Type} [Preorder S] {X Y : Type} {tag : V → Mu} {z : V → Mu → Mu}

theorem Map.const_eq (F : Map S P) (b : Prop) : F (Value.const S b) = Value.const P b := by
  by_cases h : b
  · rw [show Value.const S b = ⊤ from Value.ext fun _ => iff_true_intro h,map_top]
    exact Value.ext fun _ => (iff_true_intro h).symm
  · rw [show Value.const S b = ⊥ from Value.ext fun _ => iff_false_intro h,map_bot]
    exact Value.ext fun _ => (iff_false_intro h).symm

theorem present_at (e : Levels (Level (Labels.label tag z) X Y) P)
    (inj : Function.Injective z) (small : ∀ δ, ∃ c : V → Mu, PrefixColors z δ c)
    {i : Mu} (f : Kappa ↪ V) (tagged : ∀ a, tag (f a) = i) (γ : Mu) :
    Witness i (Map.real (e.read γ) ∘ liftReal (first _ X Y) ∘ generic (Labels.label tag z) ∘ f) := by
  refine positive (z := z ∘ f) ?_ ?_
  · intro δ
    obtain ⟨c,hc⟩ := small δ
    exact ⟨c ∘ f, fun _ _ eq => hc _ _ eq⟩
  · intro a b w hd nonfree
    have dist : Distinct (f a) (f b) (f w) :=
      ⟨f.injective.ne hd.1, f.injective.ne hd.2.1, f.injective.ne hd.2.2⟩
    obtain ⟨ν,early,split,code⟩ := Labels.nonfree_label tag z inj
      (tagged a) (tagged b) (tagged w) dist nonfree
    refine ⟨ν,⟨early,split⟩,_,Labels.real_codes ν,?_⟩
    funext m
    simp only [Function.comp_apply,Map.columns_eq,columns_pull,exact_columns _ _ _ _ dist,code]
    exact (e.read γ).const_eq _

/-- Ground data of the group lemma and a family of complete Boolean readings
suffice for both directions. No common upper level for the two uses is required. -/
theorem exact_two (e : Levels (Level (Labels.label tag z) X Y) P) (ccc : CCC P) [Nonempty P]
    (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (inj : Function.Injective z)
    (small : ∀ δ, ∃ c : V → Mu, PrefixColors z δ c)
    (present : ∀ i ∈ B, ∃ f : Kappa ↪ V, ∀ a, tag (f a) = i)
    (missing : ∀ i ∉ B, Supplies i tag z) :
    {i | ∃ x : Kappa → Real P, Witness i x} = B := by
  ext i
  constructor
  · rintro ⟨x,h⟩
    exact by_contra fun hi => incompatible (two_levels e ccc (missing i hi) ch inj x) h
  · intro hi
    obtain ⟨f,hf⟩ := present i hi
    exact ⟨_,present_at e inj small f hf Labels.zero⟩

end Continuum.BooleanTest
end
