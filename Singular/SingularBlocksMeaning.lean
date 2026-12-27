import SingularBlocks
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Blocks
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open Ordinal
open First (bounded guard noBound band)

variable {n : ℕ}
def Holds (n : ℕ) := (sentence n).holds (Rel (Tickets.Small (apex n)))

theorem specializes (h : Holds n) : Param.Holds (big n).le := by
  intro x
  let k := Param.point (big n).le
  let q := Sum.elim (fun _ : Unit => k) x
  obtain ⟨y,g⟩ := h q
  let v := Sum.elim q y
  let t := Subtype.val ∘ v
  have test : (sentence n).body.eval belongs t :=
    (Language.Matrix.absolute (closedAt _) _ _).mp g
  refine ⟨y,(Language.Matrix.absolute (closedAt _) _ _).mpr ?_⟩
  change phi.body.eval belongs t
  rw [sentence,Language.Matrix.eval_imp,First.guard,Language.Matrix.eval_and,Language.Matrix.eval_and,
    Language.Matrix.eval_ordinal,Language.Matrix.eval_or] at test
  by_cases d : (Language.Matrix.omega (ask (.inl false))).eval belongs t
  · have e := d
    rw [Language.Matrix.eval_omega,FiniteHeight.omega_inV] at e
    have m : belongs (t (ask (.inl false))) (t key) := by
      rw [e]
      exact toZFSet_mem_toZFSet_iff.mpr (by
        rw [← ord_aleph0]; exact ord_lt_ord.mpr (big n))
    have o : Checks.Ord belongs (t key) := by
      exact (Godel.ordinal _).mpr (ZFSet.isOrdinal_toZFSet _)
    exact (test ⟨o,d,m⟩).resolve_left (fail n _ _ _ t rfl e)
  rw [phi,Language.Matrix.eval_imp]
  exact fun f => (d f).elim

theorem consequences (h : Holds n) :
    (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ apex n → 2 ^ ν = Order.succ (apex n)) ∧
      Ordering.Both (big n).le := Param.conclusions (big n).le (specializes h)

open First (step Ceiling groundCeiling)
variable {P : Type} [Preorder P] {β δ : Ordinal.{0}}

theorem finiteGap (p : P) (l : (aleph δ).ord < β) (b : β < (band δ).ord) :
    ∃ μ, Ceiling β μ p := by
  obtain ⟨j,k⟩ := First.reaches (lt_ord.mp b)
  have m : β ≤ (step δ j).ord := (lt_ord.mpr k).le
  clear k
  induction j with
  | zero =>
    rw [First.zeroStep] at m
    exact (l.not_ge m).elim
  | succ j ih =>
    rcases le_or_gt β (step δ j).ord with t|t
    · exact ih t
    rw [First.nextStep] at m
    exact ⟨step δ j,groundCeiling (aleph0_le_aleph _) t
      (fun _ a => Order.lt_succ_iff.mp (lt_ord.mp (a.trans_le m))) p⟩

end Singular.Wide.Blocks
end
