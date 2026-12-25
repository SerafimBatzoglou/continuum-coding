module

public import Continuum.Challenge
public import Continuum.Presentation
public import Continuum.Split

/-! # Countable ordinal presentations and the disjoint sum Gᵢ -/

@[expose] public section

namespace Continuum

open Cardinal Ordinal

noncomputable def indexOrd (i : Mu) : Ordinal.{0} := typein (LT.lt : Mu → Mu → Prop) i

theorem indexOrd_countable (i : Mu) : (indexOrd i).card ≤ ℵ₀ := by
  apply lt_aleph_one_iff.mp
  apply lt_ord.mp
  have h := typein_lt_type (LT.lt : Mu → Mu → Prop) i
  unfold Mu at h
  rw [type_toType] at h
  exact h

/-- Strict order on a full natural number domain of type ω+i. -/
def Presents (t : Seq) (i : Mu) : Prop :=
  ∃ e : ℕ ≃ (ω + indexOrd i).ToType, ∀ a b,
    t (Cantor.pair a b) = true ↔ e a < e b

theorem exists_presentation (i : Mu) : ∃ t, Presents t i := by
  have eq : #ℕ = #(ω + indexOrd i).ToType := by
    rw [mk_nat, mk_toType, card_add, card_omega0, add_eq_left le_rfl (indexOrd_countable i)]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  exact ⟨fun k => decide (e (Cantor.unpair k).1 < e (Cantor.unpair k).2), e, fun a b => by simp⟩

theorem Presents.congr {t u : Seq} {i : Mu} (h : Presents u i)
    (e : IsoCode t u) : Presents t i := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := e
  exact ⟨g.trans f, fun a b => by rw [hg]; exact hf _ _⟩

theorem Presents.iso {t u : Seq} {i : Mu} (h : Presents t i) (k : Presents u i) :
    IsoCode t u := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨f.trans g.symm, fun a b => Bool.eq_iff_iff.mpr (by simp [hf, hg])⟩

theorem Presents.unique {t : Seq} {i j : Mu} (h : Presents t i) (k : Presents t j) :
    i = j := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  have e : typeLT (ω + indexOrd i).ToType = typeLT (ω + indexOrd j).ToType := by
    refine type_eq.mpr ⟨⟨f.symm.trans g, ?_⟩⟩
    intro x y
    change g (f.symm x) < g (f.symm y) ↔ x < y
    rw [← hg, hf, f.apply_symm_apply, f.apply_symm_apply]
  rw [type_toType, type_toType] at e
  exact typein_injective (LT.lt : Mu → Mu → Prop) (add_left_cancel e)

namespace Tags

open Presentation Hub

noncomputable def rep (i : Mu) : Seq := (exists_presentation i).choose

theorem represents (i : Mu) : Presents (rep i) i := (exists_presentation i).choose_spec

/-- The same K works for every presentation of i. -/
theorem universal_ordinal {t : Seq} {i : Mu} :
    Copy (pattern t) (K (rep i)) ↔ Presents t i :=
  universal.trans ⟨(represents i).congr, fun ht => ht.iso (represents i)⟩

theorem pair_exists : Nonempty ((Mu × ℕ) ↪ Mu) := by
  apply (Cardinal.le_def _ _).mp
  unfold Mu
  rw [mk_prod, mk_nat, mk_ord_toType, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mul_eq_left (aleph0_le_aleph _) (aleph0_le_aleph _) aleph0_ne_zero]

noncomputable def pair : (Mu × ℕ) ↪ Mu := Classical.choice pair_exists

abbrev Slot (i : Mu) := Vertex (rep i)
noncomputable def serial (i : Mu) : Slot i → ℕ :=
  Classical.choose (Countable.exists_injective_nat (Slot i))

noncomputable def label (i : Mu) (x : Slot i) : Mu := pair (i, serial i x)

theorem tag_eq {i j : Mu} {x : Slot i} {y : Slot j} (e : label i x = label j y) :
    i = j := congrArg Prod.fst (pair.injective e)

theorem label_inj (i : Mu) : Function.Injective (label i) := by
  intro x y e
  exact (Classical.choose_spec (Countable.exists_injective_nat (Slot i)))
    (congrArg Prod.snd (pair.injective e))

/-- Spare ordinals which are not vertex labels are isolated. -/
def G (i : Mu) : Triples Mu := fun x y z =>
  ∃ j : Mu, j ≠ i ∧ ∃ a b w : Slot j,
    x = label j a ∧ y = label j b ∧ z = label j w ∧ K (rep j) a b w

theorem properG (i : Mu) : ProperTriples (G i) := by
  rintro _ _ _ ⟨j, _, x, y, z, rfl, rfl, rfl, he⟩
  have h := Hub.proper _ _ _ _ he
  exact ⟨(label_inj j).ne h.1, (label_inj j).ne h.2.1, (label_inj j).ne h.2.2⟩

theorem includeK {i j : Mu} (h : j ≠ i) : Copy (K (rep j)) (G i) :=
  ⟨label j, label_inj j, fun x y z he => ⟨j, h, x, y, z, rfl, rfl, rfl, he⟩⟩

theorem restrictK {i j : Mu} {x y z : Slot j}
    (h : G i (label j x) (label j y) (label j z)) : K (rep j) x y z := by
  obtain ⟨k, _, u, v, w, hx, hy, hz, he⟩ := h
  have := tag_eq hx
  subst k
  rw [label_inj j hx, label_inj j hy, label_inj j hz]
  exact he

theorem avoid {t : Seq} {i : Mu} (ht : Presents t i) : ¬ Copy (pattern t) (G i) := by
  rintro ⟨f, hf, edges⟩
  let v := (spine t).root 0
  obtain ⟨j, hji, a, b, _, ha, hb, _⟩ :=
    edges c d (node v) (center _ (by simp) (by simp) (by simp))
  have inComp (x) : ∃ y, f x = label j y := by
    cases x with
    | c => exact ⟨a, ha⟩
    | d => exact ⟨b, hb⟩
    | node u =>
      obtain ⟨k, _, r, _, s, hr, _, hs, _⟩ :=
        edges c d (node u) (center _ (by simp) (by simp) (by simp))
      have := tag_eq (ha.symm.trans hr)
      subst k
      exact ⟨s, hs⟩
  choose g hg using inComp
  apply hji
  apply Presents.unique _ ht
  apply universal_ordinal.mp
  refine ⟨g, ?_, ?_⟩
  · intro x y he
    apply hf
    rw [hg, hg, he]
  · intro x y z e
    apply restrictK (i := i)
    rw [← hg, ← hg, ← hg]
    exact edges _ _ _ e

theorem signature {t : Seq} {i j : Mu} (ht : Presents t j) :
    Copy (pattern t) (G i) ↔ j ≠ i := by
  constructor
  · rintro h rfl
    exact avoid ht h
  · exact fun h => (universal_ordinal.mpr ht).trans (includeK h)

end Tags
end Continuum
