module

public import Continuum.Martin

/-! # Prefix bounds, the Martin's axiom obstruction, and the singular limit -/

@[expose] public section
noncomputable section
namespace Continuum.Limits
open Cardinal Set

variable (z : Kappa → Mu → Mu)

def prefixes (δ : Mu) (a : Kappa) : {i : Mu // i < δ} → Mu := fun i => z a i.val

def Few : Prop := ∀ δ, #(Set.range (prefixes z δ)) ≤ ℵ₁

theorem few_ch (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : Few z := by
  intro δ
  let _ := mu_initial δ
  exact (mk_set_le _).trans (mu_functions ch _)

theorem colors (small : Few z) (δ : Mu) : ∃ c : Kappa → Mu, PrefixColors z δ c := by
  obtain ⟨e⟩ : Nonempty (Set.range (prefixes z δ) ↪ Mu) :=
    (Cardinal.le_def _ _).mp ((small δ).trans_eq (mk_ord_toType _).symm)
  refine ⟨fun a => e ⟨_,a,rfl⟩,?_⟩
  intro a b eq i hi
  have h : prefixes z δ a = prefixes z δ b := congrArg Subtype.val (e.injective eq)
  exact congrFun h ⟨i,hi⟩

def single (i : Mu) := Labels.label (fun _ : Kappa => i) z

theorem single_tag (inj : Function.Injective z) (small : Few z) (i : Mu) :
    #(Q (single z i)) ≤ ℵ_ 2 ∧ Knaster (Q (single z i)) ∧
    (∀ (t : Task) (p : Q (single z i)), ∃ q ≤ p, q ∈ demand (single z i) t) ∧
    ∀ g : Set (Q (single z i)), DirectedOn (· ≥ ·) g →
      (∀ t, ∃ p ∈ g, p ∈ demand (single z i) t) → Test.E i :=
  ⟨forcing_size _,knaster _,dense _,fun _ dir hits =>
    (reads _ dir hits).positive inj (colors z small) (Function.Embedding.refl _) (fun _ => rfl)⟩

theorem all_tests (inj : Function.Injective z) (small : Few z) (ma : MA₂) (i : Mu) :
    Test.E i := by
  obtain ⟨g,good⟩ := meets (single z i) ma
  exact good.positive inj (colors z small) (Function.Embedding.refl _) (fun _ => rfl)

theorem all_formulas (inj : Function.Injective z) (small : Few z) (ma : MA₂)
    {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) (i : Mu) :
    Language.TestFormula.uniform.inClass
      (Language.Existential.embed hχ ∘ Language.Assembly.bitArgs Hereditary.M Hereditary.K
        (Language.Assembly.atMu i).val) :=
  (Language.TestFormula.uniform_iff hχ i).mpr (all_tests z inj small ma i)

theorem obstruction (inj : Function.Injective z) (small : Few z)
    {S : Set Mu} (proper : S ≠ Set.univ) (exactS : ∀ i, Test.E i ↔ i ∈ S) : ¬ MA₂ :=
  fun ma => proper (eq_univ_of_forall fun i => (exactS i).mp (all_tests z inj small ma i))

theorem singular_limit :
    (2 ^ ℵ₀ : Cardinal.{0}) ≠ ℵ_ Ordinal.omega0 := by
  intro eq
  have h := lt_cof_ord_power (le_refl (ℵ₀ : Cardinal.{0})) (show (1 : Cardinal.{0}) < 2 from one_lt_two)
  rw [eq,ord_aleph,Ordinal.cof_omega Ordinal.isSuccLimit_omega0,Ordinal.cof_omega0] at h
  exact h.false

end Continuum.Limits
end
