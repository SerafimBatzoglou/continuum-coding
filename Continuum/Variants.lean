module

public import Continuum.Test

/-! # Equivalence of the low-code conventions in the two drafts -/

@[expose] public section
namespace Continuum.Test

open Cardinal Ordinal

open Classical in
noncomputable def value (r : RealCode) : Ordinal.{0} :=
  if h : ∃ i, Codes r i then indexOrd h.choose else 0

theorem Codes.value_eq {r : RealCode} {i : Mu} (h : Codes r i) :
    value r = indexOrd i := by
  have hex : ∃ j, Codes r j := ⟨i, h⟩
  unfold value
  rw [dite_eq_left hex, hex.choose_spec.unique h]

def Below (x : Kappa → ColumnReal) (δ : Mu) : Triples Kappa := fun a b c =>
  value (B (x a) (x b) (x c)) < indexOrd δ

def DraftE (i : Mu) : Prop :=
  ∃ (t : Seq) (x : Kappa → ColumnReal), Presents t i ∧
    ∀ δ, ∃ color : Kappa → Mu, ¬ MonoCopy (pattern t) (Below x δ) color

theorem bigger (δ : Mu) : ∃ η : Mu, indexOrd δ < indexOrd η := by
  have h : Order.succ (indexOrd δ) < typeLT Mu := by
    unfold Mu
    rw [type_toType]
    exact (isSuccLimit_ord (aleph0_le_aleph _)).succ_lt (typein_lt_self δ)
  obtain ⟨η, he⟩ := typein_surj (LT.lt : Mu → Mu → Prop) h
  exact ⟨η, (Order.lt_succ _).trans_eq he.symm⟩

theorem low_of_below {r : RealCode} {δ : Mu} (h : value r < indexOrd δ) : Low r δ := by
  rintro ⟨i, hi, code⟩
  rw [code.value_eq] at h
  exact hi.not_gt ((typein_lt_typein (LT.lt : Mu → Mu → Prop)).mp h)

theorem below_of_low {r : RealCode} {δ η : Mu} (h : Low r δ)
    (lt : indexOrd δ < indexOrd η) : value r < indexOrd η := by
  by_cases hex : ∃ j, Codes r j
  · obtain ⟨j, code⟩ := hex
    rw [code.value_eq]
    exact lt_trans ((typein_lt_typein (LT.lt : Mu → Mu → Prop)).mpr
      (code.low_iff.mp h)) lt
  · unfold value
    rw [dite_eq_right hex]
    exact lt_of_le_of_lt (bot_le) lt

/-- Invalid code is always low in the first draft. In the TeX version it
counts as zero. Passing to a higher threshold removes the only difference. -/
theorem draft_equivalence (i : Mu) : DraftE i ↔ E i := by
  constructor
  · rintro ⟨t, x, ht, ok⟩
    refine ⟨t, x, ht, fun δ => ?_⟩
    obtain ⟨η, lt⟩ := bigger δ
    obtain ⟨color, no⟩ := ok η
    refine ⟨color, ?_⟩
    rintro ⟨f, inj, mono, edges⟩
    exact no ⟨f, inj, mono, fun a b v e => below_of_low (edges a b v e) lt⟩
  · rintro ⟨t, x, ht, ok⟩
    refine ⟨t, x, ht, fun δ => ?_⟩
    obtain ⟨color, no⟩ := ok δ
    refine ⟨color, ?_⟩
    rintro ⟨f, inj, mono, edges⟩
    exact no ⟨f, inj, mono, fun a b v e => low_of_below (edges a b v e)⟩

end Continuum.Test
