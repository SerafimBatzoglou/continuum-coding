import Continuum.RaisedLocalWellOrder

/-! # Theorem C and the Holy–Lücke instance on the full composite order -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Language SmallName SmallName.Internal Value bSet Fol
open Preparation StationaryName Large
open Values (Jech32 Jech615)
open Template Template.Boolean

variable {P : Type} [Preorder P] [Nonempty P] {n : ℕ}
open Batch (FinalBase Places Rows)
open Iteration (Plan)
open Iteration.Prescribe (LabelsAt)
open Iteration.Blocks (Entries full)

variable {V₀ : Type} {L : LabelsAt P V₀} {t : Rows n P}
    {T : Iteration.Trees (FinalBase n L) (Places n)} {D : Plan T}
    [Nonempty D.Cond] {Y : Entries D}

def BothOrders (p : P) (F : Language.Matrix (Params (n+1))) :=
  GoodAt p (powerDomain (n+1)) (powerRow F) false (Lookup.project F) ∧
  GoodAt p (smallDomain (n+1)) (resolved (powerRow F) (Pointed.formula (n+1))) true
    (Pointed.rows F)

theorem written_orders (cb : Jech32) (mc : Jech615) (w : Batch.Written t D Y)
    (key : Batch.Arrays.LiteralValues (t.move (Batch.priorPlan D))) (h : 2 ≤ n+1) (p : D.Cond) :
    BothOrders p (Tower.Syntax.matrix h) :=
  ⟨written_power_order w key h p,
    (pointed_decoder w.basis.levels mc cb (w.basis.collect _ le_rfl) p).good w.basis
      ((realizes w key h).power_list (power_large D p))⟩

/-- The same forcing order works for the closed sentence, the whole
plateau, both good orders, the fixed local definition, the ideal, and
every ground supercompact. The height parameter in the paper is m = n+1. -/
structure Conclusions (h : 3 ≤ n+2) (P : Type) [Preorder P] [Nonempty P] : Prop where
  levels : Batch.AdjustedLevels P (n+1)
  regular : RegularIn (Batch.height (n+1)) P
  size : DenseSize (Batch.width (n+2)) P
  sigma : boolean_realize_sentence (_root_.V (Value P))
    (overH (n+1) (Unified.sigma (n+2) h)) = ⊤
  plateau : ∀ j < n+2, boolean_realize_sentence (_root_.V (Value P)) (powerEq j (n+2)) = ⊤
  orders : ∀ p : P, BothOrders p (Unified.fixedMatrix h)
  fixed : LocalWellOrder P (n+1) (Unified.localOrder n h)
  ideal : Defines (Unified.fixedMatrix h) P
  large : Fact3 → Inamdar23 → Inamdar29 → ∀ δ, Supercompact δ →
    Batch.height (n+2) < δ ∧ SupercompactAfter δ P

theorem force_all (h : 3 ≤ n+2) (cb : Jech32) (mc : Jech615)
    (rule : Batch.Fact3Over) (club : Jech113aOver) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Conclusions h P := by
  obtain ⟨Q,_,_,_,t,T,D,ne,Y,_,w,key,_⟩ :=
    Batch.Arrays.written_literals n (by omega) cb mc rule club
  have wo := written_orders cb mc w key (by omega)
  exact ⟨D.Cond,_,ne,w.basis.levels,
    regular_in (Batch.height_reg n) (w.basis.points n (by omega)),w.size,
    written_sigma w key h,w.plateau,wo,local_well_order w.basis (fun p => (wo p).2),
    (realizes w key (by omega)).ideal,fun a b c _ => w.large a b c⟩

theorem holy_luecke (h : 3 ≤ n+2) (cb : Jech32) (mc : Jech615)
    (rule : Batch.Fact3Over) (club : Jech113aOver)
    (r : Fact3) (a : Inamdar23) (b : Inamdar29) {δ : Cardinal.{0}} (d : Supercompact δ) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), Batch.AdjustedLevels P (n+1) ∧
      RegularIn (Batch.height (n+1)) P ∧ Batch.height (n+1) < δ ∧ SupercompactAfter δ P ∧
      LocalWellOrder P (n+1) (Unified.localOrder n h) := by
  obtain ⟨P,_,_,f⟩ := force_all h cb mc rule club
  obtain ⟨lt,s⟩ := f.large r a b δ d
  exact ⟨P,_,_,f.levels,f.regular,(Batch.height_strict (Nat.lt_succ_self _)).trans lt,s,f.fixed⟩

end Continuum.FiniteHeight.Raised
end
