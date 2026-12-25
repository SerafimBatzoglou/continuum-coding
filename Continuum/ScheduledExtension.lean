import Continuum.AdjustedPlateau

/-! # All rows, the stationary bit and every power equality on the same adjusted iteration -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}


open Set

open Fol TableOrder
open Grove (Levels bits moveTree)
open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
variable {m : ℕ}

variable {k : ℕ}

open Iteration.Prescribe (compose_cc)

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt)
open Iteration.Blocks (Coord block digit slot past initial earlier)
open Bottom (Base head)
local notation "λ₁" => height (m+2)
local notation "K₁" => height (m+1)
variable {V : Type}

open Iteration.Blocks (Entries full)
open Iteration.Final (row)
variable [Nonempty P] {L : LabelsAt P V} {t : Rows m P}
    {T : Iteration.Trees (FinalBase m L) (Places m)} {D : Plan T}

open Large

structure Written (t : Rows m P) (D : Plan T) [Nonempty D.Cond] (Y : Entries D) : Prop where
  chain : (priorPlan D).QuotientCC (height 1)
  survives : KeepsOver (priorPlan D)
  basis : Basis D.Cond m 0
  size : DenseSize (width (m+2)) D.Cond
  decoded : (t.move (priorPlan D)).Decoded
  recorded : Schedule.Recorded D Y
  sides : ∀ b k, D.sideValue (slot b k) = row (full Y b) (internalTag (full Y b)) k
  exact : ∀ b k x, Grove.Exact ((t.move (priorPlan D)).B 0 (bottom m (b,k,x)))
    (lit (row (full Y b) (internalTag (full Y b)) k) x)
  lower : ∀ (A : Index K₁ → ℕ → Value D.Cond) p, ∃ q ≤ p, ∃ b, ∀ i r, r ≤ q →
    ¬ ∀ k, Same r (Applies.real D b k) (A i k)
  plateau : ∀ j < m+2,
    boolean_realize_sentence (_root_.V (Value D.Cond)) (powerEq j (m+2)) = ⊤

theorem Rows.Done.finish (h : t.Done 0) (cb : Jech32) (rule : Fact3Over) (club : Jech113aOver)
    (sz : #V ≤ width (m+2)) (L : LabelsAt P V) :
    ∃ (T : Iteration.Trees (FinalBase m L) (Places m)) (D : Plan T) (_ : Nonempty D.Cond)
      (Y : Entries D), Written t D Y := by
  obtain ⟨T,law⟩ := h.program L
  obtain ⟨D,Y,r⟩ := law.schedule h.scope sz
  have := plan_nonempty D
  have c := (law D).1
  have g := h.scope.last c
  have e := h.toLinked.move h.scope c
  refine ⟨T,D,‹Nonempty D.Cond›,Y,c,?_,g,total_dense h.scope sz D,
    e.decode g.levels cb (fun i l => g.points i (by omega)),r,law.side h.scope club r,
    law.branches h.scope club r,law.fresh h.scope D,law.plateau h.scope r⟩
  intro κ l p
  exact rule _ (height_reg 0) _ _ (priorPlan D) (onto_plan D)
    (regular_in (height_reg 0) (h.scope.points 0 (by omega))) c κ (Order.succ_le_iff.mpr l) p

omit [Nonempty P] in
theorem Written.large [Nonempty D.Cond] {Y : Entries D} (w : Written t D Y)
    (rules : Fact3) (a : Inamdar23) (b : Inamdar29) {δ : Cardinal.{0}} (h : Supercompact δ) :
    λ₁ < δ ∧ SupercompactAfter δ D.Cond :=
  ⟨(height_le _).trans_lt (width_lt (a _ h) _),
    after_small rules a b h w.size (width_lt (a _ h) _)⟩

end Continuum.Preparation.Batch
end
