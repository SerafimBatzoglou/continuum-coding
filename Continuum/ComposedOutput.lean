import Continuum.TowerTests

/-! # From the adjusted arithmetic to all six internal assertions in a single order -/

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

theorem composed_keys (rules : Fact3) (club : Jech113aOver)
    (height : 2 ≤ n+1) (a : Lower (n+2)) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P)
      (W : Cells (n+1) P) (G : Arithmetic (base 0) (base 1)) (X : Cells 1 P)
      (U : Stems (n+1) 1 P) (z : Layer W G X U) (L : LabelsAt P Addresses)
      (D : Plan (Bottom.Program z.current L)),
        Bottom.KeyTests (pullCells (Bottom.start D) X) ∧ NamedClauses n D.Cond := by
  obtain ⟨P,_,W,G,Y,T,z⟩ := reach rules a height
  let B := arithmetic 0 (fun i h => a i (by omega))
  have high := a (n+1) (by omega)
  have ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ := by
    simpa only [Nat.zero_add,FiniteHeight.base0,first_eq] using B.exp
  obtain ⟨h,_⟩ := Split.build height B Y T ch high z
  let _ := nonempty_of_closed (inf _) h.closed
  let π := Split.array height B Y T
  let L := keyLabels π (Split.table height B Y T)
  obtain ⟨D,F,w⟩ := Bottom.schedule h height high L
  have t := Bottom.tests h height G (Split.factorization height B Y T z) D
  have c := Bottom.clauses club h height w t
  exact ⟨_,_,inferInstance,_,B,_,_,h,L,D,t,c⟩

/-- The first tower order starts over the adjusted arithmetic. The
test literals, schedule and stationarity bits are derived on this order. -/
theorem composed_output (rules : Fact3) (club : Jech113aOver)
    (height : 2 ≤ n+1) (a : Lower (n+2)) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
      Preserving R ∧ Factored (n+1) R ∧ DenseSize (base (n+2)) R ∧
      NamedClauses n R ∧ FiniteHeight.Tower.Full.assertions R n = ⊤ ∧
      ∀ j < n+2, boolean_realize_sentence (_root_.V (Value R)) (powerEq j (n+2)) = ⊤ := by
  obtain ⟨P,_,_,W,G,X,U,h,L,D,_,c⟩ := composed_keys rules club height a
  have pr := Bottom.safe rules h height D
  have fac := (h.after (Bottom.start D) (Bottom.quotient h.closed D)).1
  exact ⟨D.Cond,_,inferInstance,pr,fac,Bottom.total_size h height D,c,
    c.force,Bottom.plateau (D := D) pr.cards c⟩

theorem composed_gch (rules : Fact3) (club : Jech113aOver) (gch : GCH)
    (n : ℕ) (height : 3 ≤ n+2) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
      Preserving R ∧ Factored (n+1) R ∧ DenseSize (base (n+2)) R ∧
      NamedClauses n R ∧ FiniteHeight.Tower.Full.assertions R n = ⊤ ∧
      ∀ j < n+2, boolean_realize_sentence (_root_.V (Value R)) (powerEq j (n+2)) = ⊤ :=
  composed_output rules club (by omega) (gch.lower _)

end Continuum.Preparation
end
