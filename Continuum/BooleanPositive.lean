module

public import Continuum.BooleanCopies
public import Continuum.BooleanCodes
public import Continuum.FurtherForcing

/-! # Simultaneous positive witnesses against every Boolean name for a monochromatic copy -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

/-- Ground presentation and colorings, with a Boolean family of column reals.
Even the monochromatic copy may use an entirely new map of the vertices. -/
def Witness (i : Mu) (x : Kappa → Real P) :=
  ∃ t : Seq, Presents t i ∧ ∀ δ : Mu, ∃ c : Kappa → Mu,
    ∀ p : P, ¬ MonoAt (pattern t) (edges x δ) c p

theorem positive {i : Mu} {z : Kappa → Mu → Mu} {x : Kappa → Real P}
    (small : ∀ δ, ∃ c : Kappa → Mu, PrefixColors z δ c)
    (displays : ∀ a b c, Distinct a b c → ¬ Free (Tags.G i) z a b c →
      ∃ h, SplitAt z a b c h ∧ ∃ r : RealCode, Codes r h ∧
        columns (x a) (x b) (x c) = fun m => Value.const P (m ∈ r)) :
    Witness i x := by
  refine ⟨Tags.rep i,Tags.represents i,?_⟩
  intro δ
  obtain ⟨color,pref⟩ := small δ
  refine ⟨color,?_⟩
  intro p bad
  let _ : Nonempty (Hub (spine (Tags.rep i)).Point) := ⟨Hub.c⟩
  have copy := possible_copy bad
  refine excludes_mono (Tags.properG i) (Tags.avoid (Tags.represents i)) pref ?_ copy
  rintro a b c hd together ⟨q,_,lo⟩
  by_contra no
  obtain ⟨h,split,r,code,eq⟩ := displays a b c hd no
  rw [edges,eq] at lo
  exact split.2 (together _ (low_lt code lo))

theorem labelled {tag : V → Mu} {z : V → Mu → Mu} (inj : Function.Injective z)
    (small : ∀ δ, ∃ color : V → Mu, PrefixColors z δ color)
    {i : Mu} (f : Kappa ↪ V) (tagged : ∀ a, tag (f a) = i) :
    Witness i (generic (Labels.label tag z) ∘ f) := by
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
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,exact_columns _ _ _ _ dist,code]

theorem selected {S : Set Mu} {z : S × Kappa → Mu → Mu} (inj : Function.Injective z)
    (small : ∀ δ, ∃ color : S × Kappa → Mu, PrefixColors z δ color) (i : S) :
    Witness i.val (fun a => generic (Labels.label (fun t : S × Kappa => t.1.val) z) (i,a)) :=
  labelled (tag := fun t : S × Kappa => t.1.val) inj small
    ⟨fun a => (i,a),fun _ _ h => congrArg Prod.snd h⟩ (fun _ => rfl)

open Limits Cardinal
theorem single_tag {z : Kappa → Mu → Mu} (inj : Function.Injective z)
    (small : Few z) (i : Mu) :
    #(Q (single z i)) ≤ ℵ_ 2 ∧ Knaster (Q (single z i)) ∧
      Witness i (generic (single z i)) :=
  ⟨forcing_size _,knaster _, labelled (tag := fun _ => i) inj
    (colors z small) (Function.Embedding.refl _) (fun _ => rfl)⟩

end Continuum.BooleanTest
end
