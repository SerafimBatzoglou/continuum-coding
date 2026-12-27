import SingularLocalRanks
import Continuum.Ambient
noncomputable section
namespace Singular.Ranks
open Continuum Language Godel Syntax Cardinal Ordinal
variable {W : Type 1} {α : Type} {v : Env W α} {a b c d : W → Z}

def FitsIn (M x y : Z) := ∃ f ∈ M, Checks.Inj belongs x y f
def Advance (M x y : Z) :=
  y.IsOrdinal ∧ x ∈ y ∧ ¬ FitsIn M y x ∧ ∀ j ∈ y, FitsIn M j x

theorem synInj (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => Checks.Inj belongs (a w) (b w) (c w)) := by
  obtain ⟨x,h⟩ := i
  obtain ⟨y,g⟩ := j
  obtain ⟨z,l⟩ := k
  exact ⟨Matrix.inj x y z,fun w => by rw [Matrix.eval_inj,h,g,l]⟩

theorem synOmega (i : Term v a) : Built v (fun w => Checks.Omega belongs (a w)) := by
  obtain ⟨x,h⟩ := i
  exact ⟨Matrix.omega x,fun w => by rw [Matrix.eval_omega,h]⟩

theorem synFits (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => FitsIn (a w) (b w) (c w)) := by
  unfold FitsIn
  apply Syntax.one i
  apply synInj <;> buildMatrix

theorem synAdvance (i : Term v a) (j : Term v b) (k : Term v c) :
    Built v (fun w => Advance (a w) (b w) (c w)) := by
  unfold Advance
  repeat' first | apply synFits | matrixStep

variable {μ : Cardinal.{0}} {M x y : Z} (l : Local μ M)
include l

theorem Local.fits (hx : x ∈ M) (hy : y ∈ M) : FitsIn M x y ↔ x.card ≤ y.card := by
  rw [← FiniteHeight.Unified.inject_iff]
  constructor
  · exact fun ⟨f,_,h⟩ => ⟨f,h⟩
  · rintro ⟨f,h⟩
    have sy : Built (base (Bool ⊕ Unit))
        (fun w => Checks.Inj belongs (w (.inl false)) (w (.inl true)) (w (.inr ()))) :=
      synInj (Syntax.first _) (Syntax.first _) (Syntax.first _)
    exact l.shrink (duoArgs x y) (by rintro (_|_) <;> assumption) sy f h

theorem Local.step (hx : x ∈ M) (hy : y ∈ M) :
    Advance M x y ↔ y = (Order.succ x.card).ord.toZFSet ∧ x ∈ y := by
  constructor
  · rintro ⟨o,m,h,g⟩
    have lt := not_le.mp (mt (l.fits hy hx).mpr h)
    have yCard : y.rank.card = y.card := by rw [← card_toZFSet,o.toZFSet_rank_eq]
    have lo := ord_le.mpr (Order.succ_le_iff.mpr (lt.trans_eq yCard.symm))
    have eq : y.rank = (Order.succ x.card).ord := by
      apply le_antisymm _ lo
      by_contra! r
      have bad : (Order.succ x.card).ord.toZFSet ∈ y := by
        rw [← o.toZFSet_rank_eq]
        exact toZFSet_mem_toZFSet_iff.mpr r
      have le := (l.fits (l.down hy bad) hx).mp (g _ bad)
      rw [card_toZFSet,card_ord] at le
      exact (Order.lt_succ _).not_ge le
    exact ⟨by rw [← eq,o.toZFSet_rank_eq],m⟩
  · rintro ⟨rfl,m⟩
    refine ⟨ZFSet.isOrdinal_toZFSet _,m,?_,?_⟩
    · rw [l.fits hy hx,card_toZFSet,card_ord]
      exact (Order.lt_succ _).not_ge
    intro j k
    exact (l.fits (l.down hy k) hx).mpr (Order.lt_succ_iff.mp
      ((ordMem ((ZFSet.isOrdinal_toZFSet _).mem k)).mp k))

theorem Local.sub (h : x ⊆ y) (hy : y ∈ M) : x ∈ M := by
  obtain ⟨κ,inf,lt,s⟩ := localBound l.big ((l.domain _).mp hy)
  have z := (Height.at_succ inf _).mp s
  exact (l.domain _).mpr (Height.mono (Order.succ_le_iff.mpr lt)
    ((Height.at_succ inf _).mpr (ZFSet.hereditarily_iff.mpr
      ⟨(ZFSet.card_mono h).trans z.self,fun _ k => z.mem (h k)⟩)))

end Singular.Ranks
end
