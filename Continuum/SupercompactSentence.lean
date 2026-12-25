import Continuum.SegmentTruth

/-! # The supercompactness axiom in the language of the model theorem -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Relative
open Cardinal Language SmallName SmallName.Internal Value bSet Fol
open Preparation StationaryName Large
open Values (Jech32 Jech615)
open Template Raised Raised.ListAt

variable {P : Type} [Preorder P] [Nonempty P] {m n : ℕ}

namespace Measure
abbrev Form := bounded_formula L_ZFC
abbrev member (x y : Fin n) : Form n := mem' (bd_var x) (bd_var y)
abbrev allIn (z : Fin n) (body : Form (n+1)) : Form n :=
  bd_all (bd_imp (member 0 z.succ) body)

/-- An initial ordinal has no injection to a smaller ordinal. -/
def initial (z : Fin n) : Form n :=
  bd_and (ordinalF z) (allIn z (bd_not (injects z.succ 0)))

/-- The variables are D, ζ, δ, with D the whole set Pδ(ζ). -/
def full : Form 3 :=
  bd_all (bd_biimp (member 0 1) (bd_and (subF 0 2)
    (bd_ex (bd_and (member 0 4) (injects 1 0)))))

/-- The set defined by the body on D belongs to U. The two new slots
in the body are the element x and the set A, in that order. -/
def mass (D U : Fin n) (body : Form (n+2)) : Form n :=
  bd_ex (bd_and (member 0 U.succ)
    (allIn D.succ (bd_biimp (member 0 1) body)))

/- Here the slots are U, D, ζ, δ. The section of R at i consists
of those x in D with (i,x) in R. All relations R are allowed. -/
def ultra : Form 4 :=
  bd_and (member 1 0) (bd_and (allIn 0 (subF 0 2))
    (bd_all (bd_imp (subF 0 2)
      (bd_biimp (bd_not (member 0 1)) (mass 2 1 (bd_not (member 0 2)))))))

def complete : Form 4 :=
  allIn 3 (bd_all (bd_imp
    (allIn 1 (mass 4 3 (edgeF 3 2 0)))
    (mass 3 2 (allIn 3 (edgeF 3 0 1)))))

def fine : Form 4 :=
  allIn 2 (mass 2 1 (member 2 0))

/-- Closure under diagonal intersections of ζ-indexed families. -/
def normal : Form 4 :=
  bd_all (bd_imp
    (allIn 3 (mass 3 2 (edgeF 3 2 0)))
    (mass 2 1 (allIn 0 (edgeF 3 0 1))))

def atCardinal : Form 2 :=
  bd_ex (bd_and full (bd_ex (bd_and ultra (bd_and complete (bd_and fine normal)))))

def supercompact : Form 1 :=
  bd_and (initial 0)
    (bd_and (bd_ex (bd_and (level 0 0) (member 0 1)))
      (bd_all (bd_imp (bd_and (initial 0) (subF 1 0)) atCardinal)))

end Measure

def largeAxiom : sentence L_ZFC := bd_ex Measure.supercompact

/-- Inamdar, Theorem 29 (pp. 11–12), conclusion for supercompactness,
applied to the nonzero part of the Boolean completion. This formulation
specifies the preserved ordinal and has no coding or iteration clauses. -/
def InamdarClosed : Prop :=
  ∀ δ, Supercompact δ → ∀ (P : Type) [Preorder P] [Nonempty P],
    #(Value P) < δ →
      evalF (P := P) (DVec.cons (ground P δ.ord) DVec.nil) Measure.supercompact = ⊤

theorem large_value (a : Inamdar23) (b : InamdarClosed)
    {δ : Cardinal.{0}} (d : Supercompact δ) (size : DenseSize (Batch.width n) P) :
    boolean_realize_sentence (_root_.V (Value P)) largeAxiom = ⊤ := by
  have i := a δ d
  have small := completion_size i size (Batch.width_lt i _)
  apply top_unique
  change ⊤ ≤ evalF (P := P) DVec.nil _
  rw [largeAxiom,ex_value]
  exact le_iSup_of_le (ground P δ.ord) (b δ d P small).ge

end Continuum.FiniteHeight.Relative
end
