import Continuum.SetRelations

/-! # The ordinal test with full power set quantifiers

The universal check for a forbidden embedding and the order isomorphisms
inside the test for low triples also use the full Boolean universe.
-/

noncomputable section
namespace Continuum.BooleanTest.Full
open Cardinal Value Test Eval SmallName Coordinates Iteration.Final

variable {P : Type} [Preorder P] [Nonempty P] {p : P}

def code (r : ℕ → Value P) (i : Mu) (f : Domain i → ℕ → Value P) :=
  (⨅ x, ⨆ a, f x a) ⊓ (injection f ⊓
    ((⨅ a, reads (r (2*a)) (lit (⨆ x, f x a))) ⊓
      ⨅ a, ⨅ b, reads (r (2*Cantor.pair a b+1))
        (lit (⨆ x, ⨆ y, f x a ⊓ (f y b ⊓ Value.const P (x < y))))))

omit [Nonempty P] in
theorem code_at (r : ℕ → Value P) (i : Mu) :
    (∃ f, (code r i f).atCond p) ↔ CodesAt r i p := by
  apply exists_congr
  intro f
  simp only [code,inf_at,all_at,injection_at,reads_iff,Same]

def above (r : ℕ → Value P) (δ : Mu) : Value P :=
  ⨆ i : Mu, ⨆ _ : δ ≤ i, (ord P (indexOrd i)).binary (nat P) (code r i)

theorem high_iff (r : ℕ → Value P) (δ : Mu) :
    above r δ = close fun q => ∃ i, δ ≤ i ∧ CodesAt r i q := by
  apply Value.ext
  intro p
  simp only [above,binary_eq,some_at]
  constructor
  · intro h q l
    obtain ⟨s,k,i,v⟩ := h q l
    obtain ⟨t,d,lt,f⟩ := v s le_rfl
    obtain ⟨a,g,e,u⟩ := f t le_rfl
    exact ⟨a,g.trans (d.trans k),i,lt,(code_at ..).mp ⟨e,u⟩⟩
  · intro h q l
    obtain ⟨s,k,i,lt,a⟩ := h q l
    obtain ⟨f,good⟩ := (code_at ..).mpr a
    exact ⟨s,k,i,fun t d => ⟨t,le_rfl,lt,fun u e =>
      ⟨u,le_rfl,f,Value.down _ (e.trans d) good⟩⟩⟩

abbrev vertices (P : Type) [Preorder P] [Nonempty P] := ord P (ℵ_ 2).ord
abbrev colors (P : Type) [Preorder P] [Nonempty P] := ord P (ℵ₁ : Cardinal.{0}).ord

def safe (x : Kappa → Real P) (t : ℕ → Value P) (δ : Mu) (c : Kappa → Mu → Value P) :=
  (⨆ v, (nat P).binary (vertices P)
    (embedding t (fun i j k => (above (columns (x i) (x j) (x k)) δ)ᶜ) c v))ᶜ

def test (P : Type) [Preorder P] [Nonempty P] (i : Mu) : Value P :=
  (vertices P).ternary (nat P) (nat P) fun x =>
    (nat P).existsRel fun t =>
      (nat P).binary (ord P (Ordinal.omega0 + indexOrd i)) fun g =>
        orderName i t g ⊓ ⨅ δ, (vertices P).binary (colors P) fun c =>
          coloring c ⊓ safe x t δ c

theorem test_eq (P : Type) [Preorder P] [Nonempty P] (i : Mu) :
    test P i = ordinalTest P i := by
  simp only [test,ternary_eq,existsRel_eq,binary_eq,safe,high_iff,ordinalTest,avoids]
  rfl

theorem prescribed {B : Set Mu} (h : Iteration.Prescribe.ExactAt B P) (i : Mu) :
    test P i = Value.const P (i ∈ B) := (test_eq P i).trans (h i)

theorem formula {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) (i : Mu) :
    (test Unit i).atCond () ↔
      Language.TestFormula.uniform.inClass
        (Language.Existential.embed hχ ∘ Language.Assembly.bitArgs Hereditary.M Hereditary.K
          (Language.Assembly.atMu i).val) := by
  rw [test_eq,remove_rep]
  exact Truth.formula_iff hχ i

end Continuum.BooleanTest.Full
end
