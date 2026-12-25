module

public import Continuum.Labels

/-! # Reading the positive bits from the finite forcing

The filter hypothesis only involves the specified dense sets. In particular
there is no assumption of a filter meeting all dense sets in its own universe.
-/

@[expose] public section
namespace Continuum.Q
open Set Test
variable {V : Type} {L : Set V → RealCode}

def requirement (L : Set V → RealCode) (s : Set V) (m cut : ℕ) : Set (Q L) :=
  {p | (m ∈ L s → ∃ k ≥ cut, p.Hit s (Cantor.pair m k)) ∧
       (m ∉ L s → ∀ q ≤ p, ∀ k ≥ p.len, ¬ q.Hit s (Cantor.pair m k))}

theorem dense_requirement (p : Q L) {s : Set V} (hs : s.ncard = 3) (m cut : ℕ) :
    ∃ q ≤ p, q ∈ requirement L s m cut := by
  by_cases h : m ∈ L s
  · obtain ⟨q, le, hit⟩ := mark p hs h cut
    exact ⟨q, le, fun _ => hit, fun no => (no h).elim⟩
  · obtain ⟨q, le, never⟩ := exclude p hs h
    exact ⟨q, le, fun yes => (h yes).elim, fun _ => never⟩

structure Reads (g : Set (Q L)) : Prop where
  directed : DirectedOn (· ≥ ·) g
  meets : ∀ s : Set V, s.ncard = 3 → ∀ m cut, ∃ p ∈ g, p ∈ requirement L s m cut

def atVertex (g : Set (Q L)) (v : V) : ColumnReal :=
  {x | ∃ p ∈ g, p.bit v (Cantor.pair x.1 x.2)}

variable {g : Set (Q L)}

theorem Reads.read (good : Reads g) (x y z : V) (hd : Distinct x y z) :
    B (atVertex g x) (atVertex g y) (atVertex g z) = L {x,y,z} := by
  let s : Set V := {x,y,z}
  have size : s.ncard = 3 := ncard_eq_three.mpr ⟨x,y,z,hd.1,hd.2.1,hd.2.2,rfl⟩
  ext m
  constructor
  · intro inf
    by_contra bad
    obtain ⟨p, hp, _, block⟩ := good.meets s size m 0
    obtain ⟨k, ⟨⟨a, ha, ax⟩, ⟨b, hb, by'⟩, ⟨c, hc, cz⟩⟩, hk⟩ :=
      inf.exists_notMem_finite (Finset.range p.len).finite_toSet
    have late : p.len ≤ k := by simpa using hk
    obtain ⟨u, hu, up, ua⟩ := good.directed p hp a ha
    obtain ⟨v, hv, vu, vb⟩ := good.directed u hu b hb
    obtain ⟨w, _, wv, wc⟩ := good.directed v hv c hc
    apply block bad w (le_trans wv (le_trans vu up)) k late
    intro t ht
    simp only [s, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact keeps (le_trans wv (le_trans vu ua)) ax
    · exact keeps (le_trans wv vb) by'
    · exact keeps wc cz
  · intro yes
    apply infinite_of_forall_exists_gt
    intro cut
    obtain ⟨p, hp, hit, _⟩ := good.meets s size m (cut + 1)
    obtain ⟨k, late, all⟩ := hit yes
    exact ⟨k, ⟨⟨p, hp, all x (by simp [s])⟩, ⟨p, hp, all y (by simp [s])⟩,
      ⟨p, hp, all z (by simp [s])⟩⟩, late⟩

/-- In the ambient universe evaluating E, only a small collection of
prefixes is required. CH is not a hypothesis in this universe. -/
theorem Reads.positive {tag : V → Mu} {z : V → Mu → Mu}
    {g : Set (Q (Labels.label tag z))} (good : Reads g)
    (inj : Function.Injective z) (small : ∀ δ, ∃ color : V → Mu, PrefixColors z δ color)
    {i : Mu} (f : Kappa ↪ V) (tagged : ∀ a, tag (f a) = i) : E i := by
  apply Test.positive (z := z ∘ f) (x := atVertex g ∘ f)
  · intro δ
    obtain ⟨c, hc⟩ := small δ
    exact ⟨c ∘ f, fun _ _ eq => hc _ _ eq⟩
  · intro a b w hd nonfree
    have dist : Distinct (f a) (f b) (f w) :=
      ⟨f.injective.ne hd.1, f.injective.ne hd.2.1, f.injective.ne hd.2.2⟩
    obtain ⟨ν, early, split, code⟩ := Labels.nonfree_label tag z inj
      (tagged a) (tagged b) (tagged w) dist nonfree
    refine ⟨ν, ⟨early, split⟩, ?_⟩
    simp only [Function.comp_apply, good.read _ _ _ dist, code]
    exact Labels.real_codes _

/-- All selected bits, simultaneously on S × κ. -/
theorem Reads.selected {S : Set Mu} {z : S × Kappa → Mu → Mu}
    {g : Set (Q (Labels.label (fun x : S × Kappa => x.1.val) z))} (good : Reads g)
    (inj : Function.Injective z)
    (small : ∀ δ, ∃ color : S × Kappa → Mu, PrefixColors z δ color) :
    S ⊆ {i | E i} := by
  intro i hi
  let f : Kappa ↪ S × Kappa :=
    ⟨fun a => (⟨i,hi⟩, a), fun _ _ h => congrArg Prod.snd h⟩
  exact good.positive inj small f (fun _ => rfl)

end Continuum.Q
