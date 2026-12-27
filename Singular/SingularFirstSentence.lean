import SingularUniform
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.First
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

def bounded (k w : α) :=
  Language.Matrix.ex k (.all (some k)
    (Language.Matrix.ex (some (some w)) (Language.Matrix.inj (some none) (some (some none)) none)))

def guard (o k : α) :=
  (Language.Matrix.ordinal k).and ((Language.Matrix.omega o).and (Language.Matrix.mem o k))

def psi : PiTwo (Unit ⊕ Param.Test) Reply :=
  ⟨(guard (ask (.inl false)) key).imp ((bounded key (give .escape)).or phi.body)⟩

theorem boundEval (k w : α) (v : α → Z) :
    (bounded k w).eval belongs v ↔
      ∃ b ∈ v k, ∀ i ∈ v k, ∃ f ∈ v w, Checks.Inj belongs i b f := by
  simp only [bounded,Language.Matrix.eval_ex,Language.Matrix.eval_all,
    Language.Matrix.eval_inj,belongs,add_some,add_none]

theorem noBound (s : κ.IsSingular) (k w : α) (v : α → Z)
    (e : v k = κ.ord.toZFSet) : ¬(bounded k w).eval belongs v := by
  rw [boundEval,e]
  rintro ⟨b,m,h⟩
  have lt := (ordMem ((ZFSet.isOrdinal_toZFSet _).mem m)).mp m
  let d := Order.succ b.card
  have l := SingularProduct.Moving.succ_lt s lt
  obtain ⟨f,_,i⟩ := h d.ord.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr l))
  have u := (FiniteHeight.Unified.inject_iff _ _).mp ⟨f,i⟩
  rw [Ordinal.card_toZFSet,card_ord] at u
  exact (Order.lt_succ _).not_ge u

def Holds (κ : Cardinal.{0}) := psi.holds (Rel (Tickets.Small κ))

theorem specializes (s : κ.IsSingular) (big : ℵ₀ < κ) (h : Holds κ) :
    Param.Holds big.le := by
  intro x
  let k := Param.point big.le
  let q := Sum.elim (fun _ : Unit => k) x
  obtain ⟨y,g⟩ := h q
  let v := Sum.elim q y
  let t := Subtype.val ∘ v
  have test : psi.body.eval belongs t := (Language.Matrix.absolute (closedAt _) _ _).mp g
  refine ⟨y,(Language.Matrix.absolute (closedAt _) _ _).mpr ?_⟩
  change phi.body.eval belongs t
  rw [psi,Language.Matrix.eval_imp,guard,Language.Matrix.eval_and,Language.Matrix.eval_and,
    Language.Matrix.eval_ordinal,Language.Matrix.eval_or] at test
  by_cases d : (Language.Matrix.omega (ask (.inl false))).eval belongs t
  · have m : belongs (t (ask (.inl false))) (t key) := by
      rw [Language.Matrix.eval_omega,FiniteHeight.omega_inV] at d
      rw [d]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (by
        rw [← ord_aleph0]; exact ord_lt_ord.mpr big)
    have o : Checks.Ord belongs (t key) := by
      exact (Godel.ordinal _).mpr (ZFSet.isOrdinal_toZFSet _)
    exact (test ⟨o,d,m⟩).resolve_left (noBound s _ _ t rfl)
  rw [phi,Language.Matrix.eval_imp]
  exact fun f => (d f).elim

theorem consequences (s : κ.IsSingular) (big : ℵ₀ < κ) (h : Holds κ) :
    (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ κ → 2 ^ ν = Order.succ κ) ∧
      Ordering.Both big.le := Param.conclusions big.le (specializes s big h)

end Singular.Wide.First
end
