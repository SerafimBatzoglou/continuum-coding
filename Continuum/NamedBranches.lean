import Continuum.NamedPrescriptions

/-! # Arbitrary witnesses for a tree request agree with the displayed tree -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I : Type} [Preorder P] [Preorder R]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {x y : Points i} {N : Stem (base i) → Value P}

open Iteration.Final (Same reads_iff)
open FiniteHeight.Tower (predicate)

def pathValue (B : FiniteHeight.Tower.Eval.Bits i P) :=
  close fun p => Nonempty (Through B p)

def changeTree {B C : FiniteHeight.Tower.Eval.Bits i P}
    (eq : ∀ k u v, Same p (B k u v) (C k u v)) (a : Through B p) : Through C p where
  D := a.D
  below := a.below
  dense := a.dense
  level h := (eq _ _ _ _ (a.below h)).mp (a.level h)
  unique := a.unique
  coherent l h g s u v :=
    (eq _ _ _ _ (u.trans (a.below h))).mp (a.coherent l h g s u v)

theorem answer {B : FiniteHeight.Tower.Eval.Bits i P} {Y : Requests i P}
    (proper : ∀ q, Proper B q) (eq : ∀ k u v b, Y k u v b = lit (B k u v) b) :
    ask Y = pathValue B := by
  have code (k u v) : Y k u v = lit (B k u v) := funext (eq k u v)
  apply Value.ext
  intro p
  constructor
  · intro m q l
    obtain ⟨s,k,Z,_,⟨a⟩,ok⟩ := m q l
    refine ⟨s,k,⟨changeTree ?_ a⟩⟩
    intro j u v
    have t := ok j u v
    rwa [code,reads_iff] at t
  · intro m q l
    obtain ⟨s,k,⟨a⟩⟩ := m q l
    refine ⟨s,k,B,proper s,⟨a⟩,fun j u v => ?_⟩
    rw [code,reads_iff]
    exact fun _ _ => Iff.rfl

theorem top_certificate {Z : Stems i i P} {X : Cells i P}
    (trees : ∀ j, Displayed A (Z j)) (h : Table.Decodes X (upperName A Z))
    (reg : RegularHeight (base i)) (cl : StationaryName.ClosurePoints (base i) P)
    (j : FiniteHeight.Index i) :
    cert X 0 i rfl j = pathValue (relation A (Z j)) := by
  rw [cert]
  exact answer (trees j).proper (top_read h reg cl j)

end Continuum.Preparation
end
