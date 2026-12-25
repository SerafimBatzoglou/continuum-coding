module

public import Continuum.BooleanPositive

/-! # Lifting the positive witnesses through arbitrary projections of orders -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

variable {R : Type} [Preorder R]

def pull (π : Projection R P) (b : Value P) : Value R where
  atCond r := b.atCond (π.proj r)
  down le := b.down (π.mono le)
  regular {r} h := by
    apply b.regular
    intro p pr
    obtain ⟨s,sr,sp⟩ := π.lift _ _ pr
    obtain ⟨t,ts,ht⟩ := h s sr
    exact ⟨_,(π.mono ts).trans sp,ht⟩

theorem pull_join {I : Type} (π : Projection R P) (b : I → Value P) :
    pull π (⨆ i, b i) = ⨆ i, pull π (b i) := by
  apply Value.ext
  intro r
  change (⨆ i, b i).atCond (π.proj r) ↔ _
  rw [some_at,some_at]
  constructor
  · intro h s sr
    obtain ⟨p,ps,i,t⟩ := h _ (π.mono sr)
    obtain ⟨u,us,up⟩ := π.lift s p ps
    exact ⟨u,us,i,(b i).down up t⟩
  · intro h p pr
    obtain ⟨s,sr,sp⟩ := π.lift _ _ pr
    obtain ⟨u,us,i,t⟩ := h s sr
    exact ⟨_,(π.mono us).trans sp,i,t⟩

theorem pull_meet {I : Type} (π : Projection R P) (b : I → Value P) :
    pull π (⨅ i, b i) = ⨅ i, pull π (b i) := by
  apply Value.ext
  intro r
  change (⨅ i, b i).atCond (π.proj r) ↔ _
  rw [all_at,all_at]
  rfl

def liftReal (π : Projection R P) (x : Real P) : Real R :=
  fun m k => pull π (x m k)

theorem columns_pull (π : Projection R P) (x y z : Real P) (m : ℕ) :
    columns (liftReal π x) (liftReal π y) (liftReal π z) m = pull π (columns x y z m) := by
  rw [columns,columns,pull_meet]
  apply iInf_congr
  intro cut
  rw [pull_join]
  apply iSup_congr
  intro k
  exact Value.ext fun _ => Iff.rfl

theorem after {tag : V → Mu} {z : V → Mu → Mu} (inj : Function.Injective z)
    (small : ∀ δ, ∃ color : V → Mu, PrefixColors z δ color)
    {i : Mu} (f : Kappa ↪ V) (tagged : ∀ a, tag (f a) = i)
    (π : Projection R (Q (Labels.label tag z))) :
    Witness i (liftReal π ∘ generic (Labels.label tag z) ∘ f) := by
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
    simp only [Function.comp_apply,columns_pull,exact_columns _ _ _ _ dist,code]
    exact Value.ext fun _ => Iff.rfl

end Continuum.BooleanTest
end
