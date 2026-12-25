import Continuum.TowerTests
import Continuum.FactoredCollection
import Continuum.JointObstruction
import Continuum.StageSets

/-! # Local negative tags and another Knaster extension of the tower -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Final (Output K Address length)
open StationaryName
variable {G : Arithmetic (base 0) (base 1)}
    {U : Stems m 1 P} {X : Cells 1 P} {W : Cells m P}

open Iteration.Prescribe Colors
open FiniteHeight.Tower.Syntax (first_eq)
variable {H : Type} [Preorder H]

open scoped Flypitch bSet
open SmallName.Internal Fol
variable {n : ℕ}
open FiniteHeight.Template.Boolean
open Limits SmallName SmallName.Coordinates SmallName.Compiled Language
variable {p : R} {i : Mu} {ρ : Projection R P}

variable [Nonempty R]

/-- The missing tag can depend on the cone. The new filter is added
by the same ground order whose dense sets witness failure of MA. -/
def ChangeBelow (p : R) (i : Mu) : Prop :=
  (∀ χ : Cardinal.{0}, ℵ_ 3 ≤ χ →
    (existsIn (args R i) TestFormula.uniform (hereditary χ))ᶜ.atCond p) ∧
  ∃ L : Set Kappa → RealCode,
    (#(Q L) ≤ ℵ_ 2 ∧ Limits.Knaster (Q L) ∧ #Limits.Task ≤ ℵ_ 2 ∧
      ∀ t a, ∃ b ≤ a, b ∈ demand L t) ∧
    knasterValue (Semantics.domain R (Q L)) = ⊤ ∧ PreservesCC ℵ₁ R (Q L) ∧
    ((Semantics.domain R (Q L)).existsRel (meetsValue (demand L)))ᶜ.atCond p ∧
    Uncollapsed (R × Q L) ∧
    ∀ χ : Cardinal.{0}, ℵ_ 3 ≤ χ →
      existsIn (args (R × Q L) i) TestFormula.uniform (hereditary χ) = ⊤

theorem ChangeBelow.witness (a : ChangeBelow p i) : (Semantics.witness R).atCond p := by
  obtain ⟨_,L,s,_,c,b,_⟩ := a
  refine Game.pick_at L ⟨s,?_,b⟩
  rw [Semantics.chain_iff.mpr c]
  trivial

theorem change_below (rules : Fact3) (z : Layer W G X U)
    (cc : ρ.QuotientCC (base 1)) (miss : (BooleanTest.Eval.ordinalTest R i)ᶜ.atCond p) :
    ChangeBelow p i := by
  have ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ := by
    simpa only [FiniteHeight.base0,first_eq] using G.exp
  obtain ⟨f,inj,small⟩ := Limits.family ch
  let L := single f i
  have fac := (z.after ρ cc).1
  have cl := z.closed
  rw [first_eq] at cl cc
  have cap := captures_quotient cl cc
  have tail := next_quotient cl cc L
  rw [← first_eq] at tail
  have post := (z.after _ tail).1
  refine ⟨fun χ hχ => ?_,L,⟨forcing_size _,knaster _,task_bound,Limits.dense _⟩,
    captured_knaster cap _,captured_cc cap L,?_,post.cards rules,fun χ hχ => ?_⟩
  · rwa [test_eq_of_bound fac.collects hχ]
  · rw [existsRel_eq]
    intro q l h
    obtain ⟨s,k,g,a⟩ := (some_at ..).mp h q le_rfl
    exact miss _ (k.trans l) (meets_positive (i := i) inj small ((meets_at ..).mp a))
  · rw [test_eq_of_bound post.collects hχ]
    exact top_unique fun q _ => meets_positive inj small (right_meets _ (Limits.dense L) q)

omit [Nonempty R] in
theorem Bottom.missing {C : Cells 1 R} (t : KeyTests C) (p : R) :
    ∃ q ≤ p, ∃ i, (BooleanTest.Eval.ordinalTest R i)ᶜ.atCond q := by
  obtain ⟨j⟩ := Continuum.Index.nonempty (inf 1)
  obtain ⟨q,l,b,m⟩ := lit_cases (keyName C j) p
  refine ⟨q,l,addressTag j (!b),?_⟩
  rw [BooleanTest.Eval.remove_rep,addressTag,t]
  intro s d h
  have e := lit_unique (Value.down _ d m) h
  cases b <;> contradiction

end Continuum.Preparation
end
