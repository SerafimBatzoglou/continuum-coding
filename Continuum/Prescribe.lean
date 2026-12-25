module

public import Continuum.QuotientChain
public import Continuum.SplitValues
public import Continuum.SuccessorNames

/-! # The two orders in Theorem B and the exact Boolean test

The second construction is uniform in the Cohen index type, the length,
the pair of tree names at every coordinate, and all prefix side choices.
-/

@[expose] public section
noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value BooleanTest Exclusion
open A (ArrayName VertexSet SplitOrder)

variable {B : Set Mu} {X I : Type} [LinearOrder I] [WellFoundedLT I]

theorem first (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    #(SplitOrder B) ≤ ℵ_ 2 ∧ ShortClosed ℵ₁ (SplitOrder B) ∧
    PairKnaster (ℵ_ 2) (SplitOrder B) ∧ ArrayName.Law (B := B) A.entry ∧
    Preparation.Enumerates (SplitOrder B) ℵ₀ ℵ₁ := by
  obtain ⟨sz,cl,kn,_⟩ := A.forcing B ch
  exact ⟨sz,cl,kn,ArrayName.forcing B ch,
    Preparation.Enumerates.keep regular_mu cl aleph0_lt_aleph_one ch⟩

abbrev OrderQ (z : VertexSet B → Mu → Mu) := Q (Labels.label (tag B) z)

def padded (z : VertexSet B → Mu → Mu) :
    DenseProjection (OrderQ z) (Level (Labels.label (tag B) z) Empty Empty) where
  graph p s := s.1.1 = p
  total p := ⟨p,le_rfl,((p,⊤),⊤),rfl⟩
  mono := by
    rintro _ _ q p rfl rfl l
    exact ⟨⟨l,fun v => nomatch v⟩,fun v => nomatch v⟩
  lift := by
    rintro _ s rfl t l
    exact ⟨_,l.1.1,t,le_rfl,rfl⟩

def levels (z : VertexSet B → Mu → Mu) :
    Levels (Level (Labels.label (tag B) z) Empty Empty) (OrderQ z) where
  read _ := (padded z).hom
  faithful _ := (padded z).faithful fun s => ⟨_,s,le_rfl,rfl⟩
  eventual p := ⟨Labels.zero,fun _ _ => (padded z).cone_range p (by
    rintro _ _ s t rfl rfl l h
    exact l.1.1.trans h)⟩

theorem bare {z : VertexSet B → Mu → Mu} (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inj : Function.Injective z) (supplies : ∀ j ∉ B, Supplies j (tag B) z) (i : Mu) :
    Eval.test (OrderQ z) i = Value.const _ (i ∈ B) := by
  have ccc : CCC (OrderQ z) := ChainCondition.ccc_iff.mp
    (Preparation.cc_of_knaster aleph0_lt_aleph_one.le Q.pairKnaster)
  apply Eval.exact_value
  intro p
  constructor
  · rintro ⟨x,h⟩
    by_contra no
    exact (two_levels (levels z) ccc (supplies i no) ch inj x).excludes p h
  · intro hi
    let f : Kappa ↪ VertexSet B := ⟨fun a => (⟨i,hi⟩,a),fun _ _ e => congrArg Prod.snd e⟩
    exact ⟨_,(present_at (levels z) inj (Labels.prefix_colors z ch) f
      (fun _ => rfl) Labels.zero).named p⟩

/-- The chain condition on the last forcing is relative to the product,
so derive the absolute one before using the two levels. -/
theorem after {z : VertexSet B → Mu → Mu} (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inj : Function.Injective z) (supplies : ∀ j ∉ B, Supplies j (tag B) z)
    {T : Trees (Base z X) I} (D : Plan T) (ccc : D.initial.QuotientCC ℵ₁) (i : Mu) :
    Eval.test D.Cond i = Value.const _ (i ∈ B) := by
  have cc : ChainCondition ℵ₁ (Base z X) :=
    Preparation.cc_of_knaster aleph0_lt_aleph_one.le (Q.pairKnaster.prod Cohen.pairKnaster)
  exact Eval.prescribed D
    (ChainCondition.ccc_iff.mp ((D.initial.quotient_iff regular_mu cc).mp ccc)) ch inj supplies i

theorem second {x : ArrayName B Unit} (h : x.Law) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    let z := x.eval h
    #(OrderQ z) ≤ ℵ_ 2 ∧ PairKnaster ℵ₁ (OrderQ z) ∧
    (∀ i, Eval.test (OrderQ z) i = Value.const _ (i ∈ B)) ∧
    ∀ (X I : Type) [LinearOrder I] [WellFoundedLT I]
      (T : Trees (Base z X) I) (D : Plan T),
      D.initial.QuotientCC ℵ₁ → ∀ i, Eval.test D.Cond i = Value.const _ (i ∈ B) := by
  have supplies (j : Mu) (m : j ∉ B) : Supplies j (tag B) (x.eval h) :=
    A.Rows.supplies_of_reindexed (ArrayName.decoded h j m)
  exact ⟨Size.finite_forcing _,Q.pairKnaster,bare ch (ArrayName.injective h) supplies,
    fun _ _ _ _ _ D => after ch (ArrayName.injective h) supplies D⟩

end Continuum.Iteration.Prescribe
end
