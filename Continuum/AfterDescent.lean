module

public import Continuum.Descent
public import Continuum.SixClauses

/-! # From the completed descent and splitting functions to one final order -/

@[expose] public section
noncomputable section
namespace Continuum.Preparation.Segment
open Cardinal Set LevelTree FiniteHeight Iteration
open FiniteHeight.Tower.Eval (asBottom)
open StationaryName

variable {n : ℕ}

theorem cast_bottom {κ ν : Cardinal.{0}} (h : κ = ν) {J : Type} {T : J → LevelTree κ}
    (indep : Independent ℵ₀ T) (norm : ∀ j, (T j).Normal) (split : ∀ j, (T j).Splitting) :
    let L := fun j => Eq.mp (congrArg LevelTree h) (T j)
    Independent ℵ₀ L ∧ (∀ j, (L j).Normal) ∧ (∀ j, (L j).Splitting) := by
  subst ν
  exact ⟨indep,norm,split⟩

variable (S : Segment (n+1) 1)

open Tags Presentation in
def Groups (z : A.VertexSet (requested S.key) → Mu → Mu) :=
  ∀ j ∉ requested S.key, ∀ (L : Set ℕ) (v : Kappa × ↥L ↪ A.VertexSet (requested S.key)),
    (∀ i k l, (v (i,l)).1 = (v (k,l)).1) →
    ∃ Y : (Slot j × ℕ) ↪ Kappa, ∀ b b₁ b₂, K (rep j) b b₁ b₂ →
      ∀ a d k l, Free (G (v (Y (b,a),l)).1.val) z
        (v (Y (b,a),l)) (v (Y (b₁,d),l)) (v (Y (b₂,k),l))

/-- Work in the intermediate model after the countably closed step.
At this point only finite bottom products are used. No chain condition
on any upper tree occurs in the hypotheses. -/
theorem assemble (height : 2 ≤ n+1) (club : Jech113a)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (pow : 2 ^ base (n+1) = base (n+1+1))
    (indep : Independent ℵ₀ (S.trees 1 le_rfl S.le))
    (norm : ∀ j, (S.trees 1 le_rfl S.le j).Normal)
    {z : A.VertexSet (requested S.key) → Mu → Mu} (inj : Function.Injective z)
    (groups : S.Groups z) :
    ∃ e : ∀ j, Numbered (asBottom S.family j), ∃ D : Plan (Final.Family z e),
      ∃ X : Blocks.Entries D, Final.Result D X ∧ Final.Clauses n D.Cond := by
  have h : Independent ℵ₀ (asBottom S.family) ∧
      (∀ j, (asBottom S.family j).Normal) ∧ (∀ j, (asBottom S.family j).Splitting) :=
    cast_bottom Tower.Syntax.first_eq indep norm (S.split 1 le_rfl S.le)
  obtain ⟨D,X,r⟩ := Final.construct height club ch (large_power pow) inj
    (fun j miss => A.Rows.supplies_of_reindexed (groups j miss)) h.1 h.2.1 h.2.2
  exact ⟨_,D,X,r,r.clauses club rfl S.supply S.correct⟩

end Continuum.Preparation.Segment
end
