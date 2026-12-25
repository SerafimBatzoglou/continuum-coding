import Continuum.CapturedProduct
import Continuum.OneMoreForcing

/-! # A missing tag on the full order gives a Knaster counterexample to Martin’s axiom -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Limits
open Cardinal Set Value SmallName SmallName.Coordinates
open Preparation Iteration.Prescribe BooleanTest SmallName.Compiled Language

variable {P : Type} [Preorder P] [Nonempty P] {B : Set Mu}

/-- The same forcing witnesses the failure of MA and changes the
internal membership test, with no restriction on the missing index. -/
def ChangeAt (P : Type) [Preorder P] [Nonempty P] (i : Mu) : Prop :=
  (∀ χ : Cardinal.{0}, ℵ_ 3 ≤ χ →
    existsIn (args P i) TestFormula.uniform (hereditary χ) = ⊥) ∧
  ∃ (L : Set Kappa → RealCode) (size : #(Q L) ≤ ℵ_ 2),
    let A := coding P (Q L) size
    knasterValue A = ⊤ ∧ PreservesCC ℵ₁ P (Q L) ∧ #Task ≤ ℵ_ 2 ∧
    (∀ t a, ∃ b ≤ a, b ∈ demand L t) ∧
    A.existsRel (meetsValue (demand L)) = ⊥ ∧
    Uncollapsed (P × Q L) ∧
    ∀ χ : Cardinal.{0}, ℵ_ 3 ≤ χ →
      existsIn (args (P × Q L) i) TestFormula.uniform (hereditary χ) = ⊤

theorem changes_joint (rules : Fact3) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    {π : Projection P (A.SplitOrder B)} (rel : π.QuotientCC ℵ₁)
    (exactB : UniformAt B P) {i : Mu} (miss : i ∉ B) : ChangeAt P i := by
  obtain ⟨z,inj,small⟩ := family ch
  let L := single z i
  have cc := split_cc ch rel
  have cap := captures_quotient A.shortClosed rel
  have tail := next_quotient A.shortClosed rel L
  refine ⟨fun χ hχ => ?_,L,forcing_size _,captured_knaster cap _,captured_cc cap L,
    task_bound,dense _,?_,all_preserved ch tail rules,fun χ hχ => ?_⟩
  · rw [exactB χ hχ]
    exact bot_unique fun _ h => (miss h).elim
  · rw [existsRel_eq]
    apply bot_unique
    intro p h
    obtain ⟨q,_,f,a⟩ := (some_at ..).mp h p le_rfl
    have hit := meets_positive (i := i) inj small ((meets_at ..).mp a)
    rw [← test_eq_of_bound cc.collects le_rfl i,exactB _ le_rfl] at hit
    exact (miss hit).elim
  · rw [test_eq_of_bound (split_cc ch tail).collects hχ]
    exact top_unique fun p _ => meets_positive inj small (right_meets _ (dense L) p)

theorem ChangeAt.obstruction {i : Mu} (h : ChangeAt P i) : Obstruction P := by
  obtain ⟨_,L,size,_,c,t,d,b,_⟩ := h
  refine ⟨L,size,knaster _,c,t,d,?_⟩
  rw [existsRel_eq] at b
  intro p F m
  exact (le_iSup (meetsValue (demand L)) F |>.trans b.le) p ((meets_at ..).mpr m)

end Continuum.Limits
end
