module

public import Continuum.Tags

/-! # The mathematical test E(i), with the actual ω₁ and ω₂ index types -/

@[expose] public section

namespace Continuum

open Cardinal Ordinal

abbrev ColumnReal := Set (ℕ × ℕ)

/-- Positions with infinitely many simultaneous ones. -/
def B (x y z : ColumnReal) : RealCode :=
  {m | Set.Infinite {k | (m,k) ∈ x ∧ (m,k) ∈ y ∧ (m,k) ∈ z}}

namespace Test

abbrev Domain (i : Mu) := (indexOrd i).ToType

/-- The even bits give the domain. All odd bits, including those involving
a point outside the domain, are checked by the second equivalence. -/
def Codes (r : RealCode) (i : Mu) : Prop :=
  ∃ f : Domain i ↪ ℕ, (∀ a, 2*a ∈ r ↔ ∃ x, f x = a) ∧
    ∀ a b, 2 * Cantor.pair a b + 1 ∈ r ↔ ∃ x y, f x = a ∧ f y = b ∧ x < y

/-- Invalid codes are low even at height zero. -/
def Low (r : RealCode) (δ : Mu) : Prop :=
  ¬ ∃ i, δ ≤ i ∧ Codes r i

theorem code_exists (i : Mu) : ∃ r, Codes r i := by
  have le : #(Domain i) ≤ #ℕ := by
    unfold Domain
    rw [mk_toType, mk_nat]
    exact indexOrd_countable i
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp le
  let r : RealCode := {k | (∃ x, k = 2 * f x) ∨
    ∃ x y, x < y ∧ k = 2 * Cantor.pair (f x) (f y) + 1}
  refine ⟨r, f, ?_, ?_⟩
  · intro a
    constructor
    · rintro (⟨x, hx⟩ | ⟨x, y, _, he⟩)
      · exact ⟨x, by omega⟩
      · omega
    · rintro ⟨x, rfl⟩
      exact Or.inl ⟨x, rfl⟩
  · intro a b
    constructor
    · rintro (⟨x, hx⟩ | ⟨x, y, lt, he⟩)
      · omega
      · have e : Cantor.pair a b = Cantor.pair (f x) (f y) := by omega
        have ab := congrArg Cantor.unpair e
        simp only [Cantor.unpair_pair, Prod.mk.injEq] at ab
        exact ⟨x, y, ab.1.symm, ab.2.symm, lt⟩
    · rintro ⟨x, y, rfl, rfl, lt⟩
      exact Or.inr ⟨x, y, lt, rfl⟩

theorem Codes.unique {i j : Mu} {r : RealCode} (h : Codes r i) (k : Codes r j) :
    i = j := by
  obtain ⟨f, df, rf⟩ := h
  obtain ⟨g, dg, rg⟩ := k
  have ex (x) : ∃ y, g y = f x := (dg _).mp ((df _).mpr ⟨x, rfl⟩)
  choose e he using ex
  have bij : Function.Bijective e := by
    constructor
    · intro x y h
      exact f.injective ((he x).symm.trans ((congrArg g h).trans (he y)))
    · intro y
      obtain ⟨x, hx⟩ := (df _).mp ((dg _).mpr ⟨y, rfl⟩)
      exact ⟨x, g.injective ((he x).trans hx)⟩
  have eq : typeLT (Domain i) = typeLT (Domain j) := by
    refine type_eq.mpr ⟨⟨Equiv.ofBijective e bij, ?_⟩⟩
    intro a b
    change e a < e b ↔ a < b
    constructor
    · intro lt
      obtain ⟨x, y, hx, hy, hxy⟩ := (rf _ _).mp ((rg _ _).mpr ⟨_, _, he a, he b, lt⟩)
      rwa [← f.injective hx, ← f.injective hy]
    · intro lt
      obtain ⟨x, y, hx, hy, hxy⟩ := (rg _ _).mp ((rf _ _).mpr ⟨a, b, rfl, rfl, lt⟩)
      rwa [← g.injective (hx.trans (he a).symm), ← g.injective (hy.trans (he b).symm)]
  unfold Domain at eq
  rw [type_toType, type_toType] at eq
  exact typein_injective (LT.lt : Mu → Mu → Prop) eq

theorem Codes.low_iff {i δ : Mu} {r : RealCode} (h : Codes r i) : Low r δ ↔ i < δ := by
  constructor
  · exact fun low => lt_of_not_ge fun le => low ⟨i, le, h⟩
  · rintro lt ⟨j, le, h'⟩
    exact lt.not_ge ((h.unique h').symm ▸ le)

def lowEdges (x : Kappa → ColumnReal) (δ : Mu) : Triples Kappa :=
  fun a b c => Low (B (x a) (x b) (x c)) δ

def E (i : Mu) : Prop :=
  ∃ (t : Seq) (x : Kappa → ColumnReal), Presents t i ∧
    ∀ δ, ∃ color : Kappa → Mu, ¬ MonoCopy (pattern t) (lowEdges x δ) color

def SplitAt (z : Kappa → Mu → Mu) (a b c : Kappa) (h : Mu) : Prop :=
  Together z h a b c ∧ ¬ (z a h = z b h ∧ z a h = z c h)

/-- Nonfree triples are required to display the exact first splitting height. -/
def Displays (i : Mu) (z : Kappa → Mu → Mu) (x : Kappa → ColumnReal) : Prop :=
  ∀ a b c, Distinct a b c → ¬ Free (Tags.G i) z a b c →
    ∃ h, SplitAt z a b c h ∧ Codes (B (x a) (x b) (x c)) h

theorem positive {i : Mu} {z : Kappa → Mu → Mu} {x : Kappa → ColumnReal}
    (small : ∀ δ, ∃ color : Kappa → Mu, PrefixColors z δ color)
    (displays : Displays i z x) : E i := by
  refine ⟨Tags.rep i, x, Tags.represents i, ?_⟩
  intro δ
  obtain ⟨color, hcol⟩ := small δ
  refine ⟨color, excludes_mono (Tags.properG i) (Tags.avoid (Tags.represents i)) hcol ?_⟩
  intro a b c dist agree low
  by_contra nonfree
  obtain ⟨h, split, code⟩ := displays a b c dist nonfree
  exact split.2 (agree _ (code.low_iff.mp low))

/-- To exclude a bit it suffices to find one bound for each sequence
working against all subsequent colorings, for the fixed countable K. -/
theorem negative {i : Mu}
    (bad : ∀ x : Kappa → ColumnReal, ∃ δ, ∀ color : Kappa → Mu,
      MonoCopy (Presentation.K (Tags.rep i)) (lowEdges x δ) color) :
    ¬ E i := by
  rintro ⟨t, x, ht, colors⟩
  obtain ⟨δ, h⟩ := bad x
  obtain ⟨color, no⟩ := colors δ
  obtain ⟨f, hf, he⟩ := Tags.universal_ordinal.mpr ht
  obtain ⟨g, hg, mono, hp⟩ := h color
  exact no ⟨g ∘ f, hg.comp hf, fun _ _ => mono _ _, fun _ _ _ edge => hp _ _ _ (he _ _ _ edge)⟩

end Test
end Continuum
