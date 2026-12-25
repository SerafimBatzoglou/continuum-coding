module

public import Continuum.NamedCopies

/-! # Exactness on each cone for Boolean presentations and colorings -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open Value Cardinal Exclusion

variable {P : Type} [Preorder P] {p : P} {x : Kappa → Real P} {j : Mu}

def Colors (c : Kappa → Mu → Value P) (p : P) : Prop :=
  (∀ a, (⨆ v, c a v).atCond p) ∧ ∀ a v w q, q ≤ p →
    (c a v).atCond q → (c a w).atCond q → v = w

/-- Neither the presentation nor the colors are required to be ground
objects. A different coloring may be supplied locally at each threshold. -/
def NamedWitness (j : Mu) (x : Kappa → Real P) (p : P) : Prop :=
  ∃ F : PermutationAt p, ∀ δ : Mu, ∀ q ≤ p, ∃ r ≤ q, ∃ c, Colors c r ∧
    ∀ s ≤ r, ¬ NamedCopy (Tags.rep j) F (edges x δ) c s

theorem Witness.named (h : Witness j x) (p : P) : NamedWitness j x p := by
  obtain ⟨t,ht,avoid⟩ := h
  obtain ⟨e,rfl⟩ := (Presented.presents_iff _ _).mp ht
  refine ⟨PermutationAt.constant p e,?_⟩
  intro δ q _
  obtain ⟨c,hc⟩ := avoid δ
  refine ⟨q,le_rfl,fun i v => Value.const P (c i = v),⟨?_,?_⟩,?_⟩
  · exact fun a => (some_at ..).mpr fun r _ => ⟨r,le_rfl,c a,rfl⟩
  · intro a v w r _ hv hw
    exact (show c a = v from hv).symm.trans hw
  · exact fun s _ bad => hc _ (NamedCopy.constant bad)

theorem Blocked.excludes (h : Blocked j x) (p : P) : ¬ NamedWitness j x p := by
  rintro ⟨F,colors⟩
  obtain ⟨β,_,bad⟩ := h
  obtain ⟨q,qp,c,total,avoid⟩ := colors β p le_rfl
  obtain ⟨r,rq,copy⟩ := bad c q total.1
  exact avoid _ rq (NamedCopy.compose F (rq.trans qp) copy)

end Continuum.BooleanTest

namespace Continuum.Iteration
open Cardinal Exclusion BooleanTest

variable {B : Set Mu} {X I : Type} [LinearOrder I] [WellFoundedLT I]
    {z : B × Kappa → Mu → Mu} {T : Trees (Base z X) I}

theorem Plan.named_exact (D : Plan T) (ccc : CCC D.Cond)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (inj : Function.Injective z)
    (missing : ∀ i ∉ B, Supplies i (tag B) z) (p : D.Cond) (i : Mu) :
    (∃ x : Kappa → Real D.Cond, NamedWitness i x p) ↔ i ∈ B := by
  constructor
  · rintro ⟨x,h⟩
    exact by_contra fun hi => (D.block ccc ch inj (missing _ hi) x).excludes p h
  · intro hi
    obtain ⟨x,hx⟩ := (Set.ext_iff.mp (D.exact_tags ccc ch inj missing) i).mpr hi
    exact ⟨x,hx.named p⟩

end Continuum.Iteration
end
