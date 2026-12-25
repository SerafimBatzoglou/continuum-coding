module

public import Continuum.Test

/-!
# The paired-bit version of the sentence
Typed semantics of (L), (T), (U), with both totality clauses.
-/

@[expose] public section

namespace Continuum

open Cardinal Ordinal

namespace Guards

/-- An injection between ordinal domains. -/
def Inj (a b : Ordinal.{0}) := Nonempty (a.ToType ↪ b.ToType)

theorem inj_iff (a b : Ordinal.{0}) : Inj a b ↔ a.card ≤ b.card := by
  rw [Inj, ← le_def, mk_toType, mk_toType]

/-- Having the small injections and no counterexample identifies the
initial ordinal of the successor cardinal, even among non-cardinals. -/
theorem successor (o m : Ordinal.{0}) :
    ((∀ a < m, Inj a o) ∧ ¬ Inj m o) ↔ m = (Order.succ o.card).ord := by
  simp only [inj_iff]
  constructor
  · rintro ⟨small, large⟩
    refine le_antisymm (le_of_not_gt fun lt => ?_) (ord_le.mpr (Order.succ_le_iff.mpr
      (not_le.mp large)))
    have bad := small _ lt
    rw [card_ord] at bad
    exact (Order.lt_succ _).not_ge bad
  · rintro rfl
    rw [card_ord]
    exact ⟨fun _ ha => Order.lt_succ_iff.mp (lt_ord.mp ha), (Order.lt_succ _).not_ge⟩

theorem genuine (m k : Ordinal.{0}) :
    (((∀ a < m, Inj a ω) ∧ ¬ Inj m ω) ∧ ((∀ a < k, Inj a m) ∧ ¬ Inj k m)) ↔
      m = (ℵ₁ : Cardinal.{0}).ord ∧ k = (ℵ_ 2 : Cardinal.{0}).ord := by
  rw [successor, successor, card_omega0, succ_aleph0]
  constructor <;> rintro ⟨rfl, rfl⟩ <;> simp [succ_aleph, one_add_one_eq_two]

end Guards

namespace Paired

open Classical in
noncomputable def pick (a : Set Mu) (i : Mu) : Bool := decide (i ∈ a)

variable (pack : Mu × Bool ↪ Mu)
noncomputable def target (a : Set Mu) : Set Mu := Set.range fun i => pack (i, pick a i)

def Selects (a : Set Mu) : Prop := ∀ i, Test.E (pack (i, pick a i))

theorem selects_iff {key a : Set Mu} (h : {i | Test.E i} = target pack key) :
    Selects pack a ↔ a = key := by
  constructor
  · intro sel
    have he (i : Mu) : pick a i = pick key i := by
      have mem : pack (i, pick a i) ∈ {j | Test.E j} := sel i
      rw [h] at mem
      obtain ⟨k, hk⟩ := mem
      obtain ⟨rfl, he⟩ := Prod.mk.inj (pack.injective hk)
      exact he.symm
    ext i
    simpa [pick] using Bool.eq_iff_iff.mp (he i)
  · rintro rfl i
    change pack _ ∈ {j | Test.E j}
    rw [h]
    exact ⟨i, rfl⟩

variable (D : Set Mu → Lambda → RealCode → Prop)

def F (b : Lambda) (x : RealCode) : Prop :=
  ∃ a, Selects pack a ∧ D a b x

theorem graph {key : Set Mu} (h : {i | Test.E i} = target pack key)
    (b : Lambda) (x : RealCode) : F pack D b x ↔ D key b x := by
  simp [F, selects_iff pack h]

structure Clauses (R : Lambda → RealCode → Prop) : Prop where
  lower : Challenge.Outside
  total : ∀ b, ∃ x, R b x
  covers : ∀ x, ∃ b, R b x
  unique : ∀ b x y, R b x → R b y → x = y

theorem of_enumeration {key : Set Mu} (h : {i | Test.E i} = target pack key)
    (lower : (ℵ_ 3 : Cardinal.{0}) ≤ 𝔠) (r : Lambda → RealCode)
    (onto : Function.Surjective r) (read : ∀ b x, D key b x ↔ x = r b) :
    Clauses (F pack D) := by
  have he (b x) : F pack D b x ↔ x = r b := (graph pack D h b x).trans (read b x)
  refine ⟨Challenge.outside_iff.mpr lower, fun b => ⟨r b, (he _ _).mpr rfl⟩, ?_, ?_⟩
  · intro x
    obtain ⟨b, hb⟩ := onto x
    exact ⟨b, (he _ _).mpr hb.symm⟩
  · intro b x y hx hy
    exact ((he _ _).mp hx).trans ((he _ _).mp hy).symm

namespace Clauses
variable {R : Lambda → RealCode → Prop} (h : Clauses R)

include h in
theorem continuum : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ_ 3 := by
  have good : Challenge.Good (I := Mu) (D := Unit) (fun _ b x _ => R b x) ∅ :=
    ⟨fun x => (h.covers x).imp (fun _ hx => ⟨(), hx⟩), fun b x y _ _ => h.unique b x y⟩
  exact le_antisymm (Challenge.upper _ good) (Challenge.outside_iff.mp h.lower)

/-- The least-code construction is meaningful without injectivity of
the map from codes onto the reals. -/
noncomputable def least (x : RealCode) : Lambda :=
  wellFounded_lt.min {b | R b x} (h.covers x)

theorem read_least (x : RealCode) : R (h.least x) x :=
  wellFounded_lt.min_mem {b | R b x} (h.covers x)

theorem least_injective : Function.Injective h.least := by
  intro x y e
  exact h.unique _ _ _ (h.read_least x) (e.symm ▸ h.read_least y)

/-- The existential comparison from the manuscript. -/
theorem compare (x y : RealCode) :
    h.least x < h.least y ↔
      ∃ b, R b x ∧ ∀ c ≤ b, ∃ z, R c z ∧ z ≠ y := by
  constructor
  · intro lt
    refine ⟨h.least x, h.read_least x, ?_⟩
    intro c hc
    obtain ⟨z, hz⟩ := h.total c
    refine ⟨z, hz, ?_⟩
    rintro rfl
    exact (lt_of_le_of_lt hc lt).not_ge
      (WellFoundedLT.min_le (s := {k | R k z}) hz)
  · rintro ⟨b, hb, hy⟩
    have l : h.least x ≤ b := WellFoundedLT.min_le (s := {k | R k x}) hb
    apply lt_of_le_of_lt l
    by_contra! hle
    obtain ⟨z, hz, hz'⟩ := hy (h.least y) hle
    exact hz' (h.unique _ _ _ hz (h.read_least y))

theorem least_range_type :
    typeLT (Set.range h.least) = (ℵ_ 3 : Cardinal.{0}).ord := by
  have sub : typeLT (Set.range h.least) ≤ typeLT Lambda :=
    RelEmbedding.ordinal_type_le (⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩ :
      (LT.lt : Set.range h.least → Set.range h.least → Prop) ↪r
        (LT.lt : Lambda → Lambda → Prop))
  unfold Lambda at sub
  rw [type_toType] at sub
  apply le_antisymm sub
  apply ord_le.mpr
  rw [card_type, mk_range_eq _ h.least_injective]
  exact le_of_eq (mk_set_nat.trans h.continuum).symm

end Clauses
end Paired
end Continuum
