import Continuum.CompositePositive
import Continuum.ExactFormula

/-! # The fixed membership test over the full two-step order -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

open Preparation SmallName.Compiled Language

theorem uniform_after [Nonempty P] (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (π : Projection P (CodingOrder B)) (cc : ChainCondition (ℵ_ 2) P)
    (i : Mu) (hi : i ∈ B) {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) :
    existsIn (args P i) TestFormula.uniform (hereditary χ) = ⊤ :=
  (test_eq_of_bound cc.collects hχ i).trans (test_positive ch π i hi)

theorem coding_size (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    #(CodingOrder B) ≤ ℵ_ 2 := by
  let pack (q : CodingOrder B) := (q.first,q.part)
  have inj : Function.Injective pack := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact congrArg₂ Combined.mk (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact (mk_le_of_injective inj).trans (Size.prod (Size.splitting B ch) (Size.finite_forcing _))

theorem two_step (rules : Fact3) (B : Set Mu) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
    #(A.SplitOrder B) ≤ ℵ_ 2 ∧ ShortClosed ℵ₁ (A.SplitOrder B) ∧
    PairKnaster (ℵ_ 2) (A.SplitOrder B) ∧ Uncollapsed (A.SplitOrder B) ∧
    #(FinitePart (A.VertexSet B)) ≤ ℵ_ 2 ∧ knaster (splitLabels (tag B)) = ⊤ ∧
    #(CodingOrder B) ≤ ℵ_ 2 ∧ Uncollapsed (CodingOrder B) ∧
    ∀ (χ : Cardinal.{0}), ℵ_ 3 ≤ χ → ∀ i ∈ B,
      existsIn (args (CodingOrder B) i) TestFormula.uniform (hereditary χ) = ⊤ := by
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  obtain ⟨size,cl,k,u,_⟩ := begin_prescription rules B ch
  exact ⟨size,cl,k,u,Size.finite_forcing _,knaster_value cl _,coding_size B ch,
    Combined.uncollapsed rules _ cl k,fun _ hχ i hi =>
      uniform_after ch (Projection.id _) (Combined.cc _ k) i hi hχ⟩

end Continuum.Iteration.Prescribe
end
