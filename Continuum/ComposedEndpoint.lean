import Continuum.ComposedSentence
import Continuum.LocalChange

/-! # The closed assertions, preservation and destructive forcing on one order -/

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

/-- The plateau here follows from the closed sentence on every cone. -/
theorem plateau_tower [Nonempty R] (pr : Preserving R) (fac : Factored (n+1) R)
    (height : 3 ≤ n+2)
    (sat : boolean_realize_sentence (_root_.V (Value R))
      (overH (n+1) (FiniteHeight.Unified.sigma (n+2) height)) = ⊤) (j : ℕ) (l : j < n+2) :
    boolean_realize_sentence (_root_.V (Value R)) (powerEq j (n+2)) = ⊤ := by
  apply top_unique
  intro p _
  apply le_cone.mp
  exact plateau_of_levels (F := FiniteHeight.Tower.Syntax.matrix (n := n) (by omega))
    (p := p) (finite_uncollapsed pr.cards) fac.collects (le_top.trans sat.ge)
    (show j ≤ n+1 by omega)

/-- All conclusions refer to the same forcing. A negative test can
be chosen locally, and each negative test gives a Knaster extension. -/
structure TowerOutput (h : 3 ≤ n+2) (R : Type) [Preorder R] [Nonempty R] : Prop where
  preserves : Preserving R
  factors : Factored (n+1) R
  size : DenseSize (base (n+2)) R
  stage : Semantics.stage h R .finish = ⊤
  sigma : boolean_realize_sentence (_root_.V (Value R))
    (overH (n+1) (FiniteHeight.Unified.sigma (n+2) h)) = ⊤
  plateau : ∀ j < n+2, boolean_realize_sentence (_root_.V (Value R)) (powerEq j (n+2)) = ⊤
  ideal : DefinesIdeal R h
  missing : ∀ p : R, ∃ q ≤ p, ∃ i, (BooleanTest.Eval.ordinalTest R i)ᶜ.atCond q
  changes : ∀ (p : R) i, (BooleanTest.Eval.ordinalTest R i)ᶜ.atCond p → ChangeBelow p i

theorem composed_endpoint (rules : Fact3) (club : Jech113aOver)
    (h : 3 ≤ n+2) (a : Lower (n+2)) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), TowerOutput h R := by
  have hi : 2 ≤ n+1 := by omega
  obtain ⟨P,_,_,W,G,X,U,z,L,D,t,c⟩ := composed_keys rules club hi a
  have pr := Bottom.safe rules z hi D
  have rel := Bottom.quotient z.closed D
  have f := (z.after (Bottom.start D) rel).1
  obtain ⟨sat,ideal⟩ := closed_tower pr f h c
  have change (p : D.Cond) (i) (miss : (BooleanTest.Eval.ordinalTest D.Cond i)ᶜ.atCond p) :=
    change_below rules z rel miss
  refine ⟨D.Cond,_,_,pr,f,Bottom.total_size z hi D,?_,sat,plateau_tower pr f h sat,ideal,
    Bottom.missing t,change⟩
  rw [Semantics.stage,inf_eq_top_iff,inf_eq_top_iff]
  refine ⟨c.force,top_unique ?_,sat⟩
  intro p _
  apply Value.regular
  intro q _
  obtain ⟨r,l,i,b⟩ := Bottom.missing t q
  exact ⟨r,l,(change r i b).witness⟩

theorem endpoint_gch (rules : Fact3) (club : Jech113aOver) (gch : GCH) (h : 3 ≤ n+2) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), TowerOutput h R :=
  composed_endpoint rules club h (gch.lower _)

end Continuum.Preparation
end
