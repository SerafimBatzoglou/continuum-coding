module

public import Continuum.Intermediate
public import Continuum.MartinValues

/-! # Cardinal preservation and the optional adjustment

The two preservation inputs are the two clauses of Fact 3, p. 1 of
Math 512, More Notes on Forcing (Rutgers), in Boolean graph form.
The closure convention there is closure for lengths strictly less
than the indicated cardinal. See also Jech, Set Theory, 15.3, 15.6
and 15.8. No upper preservation claim is made for the adjustment.
-/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value FiniteHeight Large

/-- No cone admits a surjection from a smaller ground ordinal. -/
def Preserved (P : Type) [Preorder P] (κ : Cardinal.{0}) :=
  ∀ (α : Ordinal.{0}), α < κ.ord → ∀ p : P, ∀ f : α.ToType → Continuum.Index κ → Value P,
    (∀ i, (⨆ y, f i y).atCond p) →
    (∀ q ≤ p, ∀ i y z, (f i y).atCond q → (f i z).atCond q → y = z) →
    ¬ ∀ y, (⨆ i, f i y).atCond p

structure Fact3 : Prop where
  chain : ∀ (ρ : Cardinal.{0}), RegularHeight ρ →
    ∀ (P : Type) [Preorder P] [Nonempty P], ChainCondition ρ P → ∀ κ ≥ ρ, Preserved P κ
  closed : ∀ (ρ : Cardinal.{0}), RegularHeight ρ →
    ∀ (P : Type) [Preorder P] [Nonempty P], ShortClosed ρ P → ∀ κ ≤ ρ, Preserved P κ

/-- The uncountable cardinals, including singular ones. -/
def Uncollapsed (P : Type) [Preorder P] := ∀ κ > ℵ₀, Preserved P κ

/-- Gödel's GCH theorem specialized to working in L (Jech 13.20). -/
def GCH := ∀ a : Ordinal.{0}, 2 ^ ℵ_ a = ℵ_ (a+1)

variable {P : Type} [Preorder P] {m i : ℕ}

theorem GCH.lower (g : GCH) (m : ℕ) : Lower (m+1) := by
  intro j _
  simpa [base] using g j

theorem arithmetic_ready (g : Lower (m+1)) :
    2 ^ base m = base (m+1) ∧ base (m+1) ^ base m = base (m+1) ∧
    (∀ i ≤ m+1, ∀ κ < base i, base i ^ κ ≤ base i) ∧
    ∀ i < m, Sealing.Arithmetic (base i) (base (i+1)) := by
  have h := g m (Nat.lt_succ_self _)
  exact ⟨h,large_power h,fun i l => power i (fun j k => g j (k.trans_le l)),
    fun i l => arithmetic i (fun j k => g j (by omega))⟩

theorem nonempty_of_closed {ρ : Cardinal.{0}} (inf : ℵ₀ ≤ ρ)
    (cl : ShortClosed ρ P) : Nonempty P := by
  obtain ⟨a,_,least⟩ := wellFounded_lt.has_min (univ : Set (Continuum.Index ρ))
    ⟨Classical.choice (Continuum.Index.nonempty inf),mem_univ _⟩
  have empty : IsEmpty ↥(Iio a) := ⟨fun b => least _ (mem_univ _) b.property⟩
  obtain ⟨p,_⟩ := cl a (fun b => isEmptyElim b) (fun {b} => isEmptyElim b)
  exact ⟨p⟩

theorem adjust_current (rules : Fact3) (i : ℕ) (arith : Lower i) :
    (∀ κ ≤ base (i+1), Preserved (Adjust (base i)) κ) ∧
    (∀ j < i+1, Enumerates (Adjust (base i)) (base j) (base (j+1))) ∧
    (Inamdar23 → Inamdar29 → ∀ δ, Supercompact δ → Survives δ (Adjust (base i))) := by
  obtain ⟨cl,enum⟩ := adjustment i arith
  let _ := nonempty_of_closed (Tower.inf _) cl
  exact ⟨rules.closed _ (Tower.regular _) _ cl,enum,fun h s _ d => Large.adjustment h s d i⟩

theorem Keeps.all_cardinals (k : Keeps m (i+1) P) (rules : Fact3) : Uncollapsed P := by
  let _ := nonempty_of_closed (Tower.inf _) k.closed
  intro κ _
  rcases le_or_gt κ (base (i+1)) with l|l
  · exact rules.closed _ (Tower.regular i) _ k.closed _ l
  · exact rules.chain _ (Tower.regular _) _ k.cc _ (by rw [← succ]; exact Order.succ_le_iff.mpr l)

theorem ccc_all [Nonempty P] (rules : Fact3) (ccc : CCC P) : Uncollapsed P := by
  intro κ l
  exact rules.chain _ regular_mu P (ChainCondition.ccc_iff.mpr ccc) _
    (succ_aleph0.ge.trans (Order.succ_le_iff.mpr l))

open Iteration Iteration.Final in
theorem final_step (rules : Fact3) (height : 2 ≤ i+1) (S : Segment (i+1) 1)
    (club : StationaryName.Jech113a) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (pow : 2 ^ base (i+1) = base (i+1+1))
    (indep : LevelTree.Independent ℵ₀ (S.trees 1 le_rfl S.le))
    (norm : ∀ j, (S.trees 1 le_rfl S.le j).Normal)
    {x : A.ArrayName (requested S.key) Unit} (law : x.Law) :
    ∃ e : ∀ j, Numbered (Tower.Eval.asBottom S.family j), ∃ D : Plan (Family (x.eval law) e),
      CCC D.Cond ∧ Uncollapsed D.Cond ∧ Clauses i D.Cond ∧
      (Inamdar23 → Inamdar29 → ∀ δ, Supercompact δ → base (i+1) < δ ∧ Survives δ D.Cond) ∧
      ∃ L, #(Q L) ≤ ℵ_ 2 ∧ Limits.Knaster (Q L) ∧ PreservesCC ℵ₁ D.Cond (Q L) ∧
        #Limits.Task ≤ ℵ_ 2 ∧ (∀ t a, ∃ b ≤ a, b ∈ Limits.demand L t) ∧
        ∀ p : D.Cond, ∀ F, ¬ Limits.MeetsAt p (Limits.demand L) F := by
  obtain ⟨e,D,cc,_,a,k,s⟩ := S.final_order height club ch pow indep norm law
  exact ⟨e,D,cc,ccc_all rules cc,a,s,Limits.forced_obstruction ch cc
    (Limits.requested_proper S.key) k⟩

end Continuum.Preparation
end
