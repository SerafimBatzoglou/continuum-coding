import Continuum.RegionChain

/-! # Theorem B with trees, side choices and ccc local to each selected length -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation
open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Proper bits proper)
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {p q : P} {a : Value P} {Z W : FiniteHeight.Tower.Eval.Bits 1 P}

open scoped Flypitch bSet
open SmallName.Internal bSet
variable {B : Set Mu} {u v : Ordinal.{0}} {b : Value (A.SplitOrder B)}

abbrev BranchInputs (B : Set Mu) (u v : Ordinal.{0}) (b : Value (A.SplitOrder B)) :=
  v.ToType → Bool → TreeInput (Region (toA B u.ToType) b)

def branchPairs (N : BranchInputs B u v b) : LocalInputs B u v b :=
  fun i s => from_region (N i s)

abbrev branchPlan (N : BranchInputs B u v b) := treePlan (completedPairs (branchPairs N))

def UsesData {N : BranchInputs B u v b} (D : branchPlan N) (f : LocalSides (branchPairs N)) :=
  (∀ i s k x y, pull (forgetRegion (toA B u.ToType) b)
    ((completedPairs (branchPairs N) i s).Z k x y) = (N i s).Z k x y) ∧
    AgreesHere D f ∧ Implements D (completedSides f)

theorem uses_data {N : BranchInputs B u v b} {D : branchPlan N} {f : LocalSides (branchPairs N)}
    (h : Implements D (completedSides f)) : UsesData D f :=
  ⟨fun i s => inputs_agree (N i s),agrees_here h,h⟩

/-- No tree, prefix choice, or chain hypothesis needs to be specified
where the generic selects a different pair of ordinals. The truth set
is computed for arbitrary names for the hereditary height. -/
theorem localized_prescription (rules : Fact3) (B : Set Mu)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
    #(A.SplitOrder B) ≤ ℵ_ 2 ∧ ShortClosed ℵ₁ (A.SplitOrder B) ∧
    PairKnaster (ℵ_ 2) (A.SplitOrder B) ∧ Uncollapsed (A.SplitOrder B) ∧
    #(FinitePart (A.VertexSet B)) ≤ ℵ_ 2 ∧ knaster (splitLabels (tag B)) = ⊤ ∧
    #(CodingOrder B) ≤ ℵ_ 2 ∧ Prescribed B (CodingOrder B) ∧
    (∀ X : Type, Prescribed B (WithCohen B X)) ∧
    ∀ x y : Obj (A.SplitOrder B), ordinalValue x = ⊤ → ordinalValue y = ⊤ →
      ∃ (J : Type) (C : ChoiceName (A.SplitOrder B) J) (u v : J → Ordinal.{0}),
        (∀ j, C.value j ≤ (x =ᴮ ground _ (u j)) ⊓ (y =ᴮ ground _ (v j))) ∧
        ∀ (N : ∀ j, BranchInputs B (u j) (v j) (C.value j))
          (f : ∀ j, LocalSides (branchPairs (N j))),
          ∃ D : ∀ j, branchPlan (N j), (∀ j, UsesData (D j) (f j)) ∧
            (∀ p : A.SplitOrder B, ∃ r : Mixture C D, (mixFirst C D).proj r ≤ p) ∧
            (∀ r : Mixture C D, ((x =ᴮ ground _ (u r.idx)) ⊓
              (y =ᴮ ground _ (v r.idx))).atCond ((mixFirst C D).proj r)) ∧
            ((∀ j, (activeProduct (D j) (C.value j)).QuotientCC ℵ₁) →
              ChainCondition (ℵ_ 2) (Mixture C D) ∧ Prescribed B (Mixture C D)) := by
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  obtain ⟨size,cl,k,u,sz,h,s,_,_,all⟩ := named_lengths rules B ch
  obtain ⟨bare,prod⟩ := prescribed_basic rules B ch
  refine ⟨size,cl,k,u,sz,h,s,bare,prod,?_⟩
  intro x y hx hy
  obtain ⟨J,C,l,t,e,z⟩ := all x y hx hy
  refine ⟨J,C,l,t,e,?_⟩
  intro N f
  obtain ⟨D,imp,d,eq,g⟩ := z (fun j => completedPairs (branchPairs (N j)))
    (fun j => completedSides (f j))
  refine ⟨D,fun j => uses_data (imp j),d,eq,?_⟩
  intro cc
  have c := fun j => selected_cc _ _ (cc j)
  exact ⟨(g c).1,prescribed_mixture rules ch C D c⟩

end Continuum.Iteration.Prescribe
end
