import Continuum.ComposedOutput
import Continuum.FactoredCollection
import Continuum.JointIdeal

/-! # The closed sentence and ideal on the complete tower -/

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

theorem closed_tower [Nonempty P] (pr : Preserving P) (fac : Factored (n+1) P)
    (height : 3 ≤ n+2) (c : NamedClauses n P) :
    boolean_realize_sentence (_root_.V (Value P))
      (overH (n+1) (FiniteHeight.Unified.sigma (n+2) height)) = ⊤ ∧ DefinesIdeal P height := by
  have hi : 2 ≤ n+1 := by omega
  have lev := finite_uncollapsed pr.cards
  have val := FiniteHeight.Values.realizes fac.points fac.collects hi
  have sat : boolean_realize_sentence (_root_.V (Value P))
      (overH (n+1) (FiniteHeight.Unified.sigma (n+2) height)) = ⊤ := closed_named lev fac.collects val c
  have t (p : P) := sigma_ideal_of_levels lev fac.collects height (p := p)
    (le_top.trans sat.ge) le_rfl
  exact ⟨sat,fun x => ⟨Value.ext fun p => (t p x).1,Value.ext fun p => (t p x).2⟩⟩

theorem composed_sentence (rules : Fact3) (club : Jech113aOver)
    (height : 3 ≤ n+2) (a : Lower (n+2)) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
      Preserving R ∧ Factored (n+1) R ∧ DenseSize (base (n+2)) R ∧
      FiniteHeight.Tower.Full.assertions R n = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value R))
        (overH (n+1) (FiniteHeight.Unified.sigma (n+2) height)) = ⊤ ∧
      (∀ j < n+2, boolean_realize_sentence (_root_.V (Value R)) (powerEq j (n+2)) = ⊤) ∧
      DefinesIdeal R height := by
  obtain ⟨R,_,_,pr,fac,sz,c,h,eq⟩ := composed_output rules club (n := n) (by omega) a
  obtain ⟨sat,ideal⟩ := closed_tower pr fac height c
  exact ⟨R,_,_,pr,fac,sz,h,sat,eq,ideal⟩

end Continuum.Preparation
end
