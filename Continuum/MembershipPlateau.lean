module

public import Continuum.Ambient

/-! # The semantic implication with all cardinal and power-set tests in membership form -/

@[expose] public section
namespace Continuum.FiniteHeight.Unified
open Language Language.Checks Cardinal

variable {n : ℕ}

def Cardinals (a : Fin (n+1) → ZFSet.{0}) :=
  (∃ l, Lists belongs a l) ∧ ∀ f, ¬ Escape belongs a f

theorem cardinals_iff (a : Fin (n+1) → ZFSet.{0}) :
    Cardinals a ↔ ∀ i, a i = r i.val := by
  constructor
  · rintro ⟨⟨l,h⟩,no⟩ i
    induction i using Fin.induction with
    | zero =>
      exact ((omega_inV _).mp h.first).trans (zero_val n).symm
    | succ j ih =>
      obtain ⟨o,le,eq⟩ := upper h j.succ
      have bad : ¬ ∃ f, Inj belongs (a j.succ) (a j.castSucc) f :=
        fun ⟨f,g⟩ => no f ⟨j,g⟩
      rw [inject_iff,ih,eq,r,Ordinal.card_toZFSet,Ordinal.card_toZFSet,card_ord] at bad
      refine eq.trans (congrArg Ordinal.toZFSet (le_antisymm le ?_))
      change (base (j.val+1)).ord ≤ o
      rw [← succ,Cardinal.ord_le]
      exact Order.succ_le_iff.mpr (not_le.mp bad)
  · intro eq
    obtain ⟨l,h,_⟩ := valid (m := n)
    have t : a = Subtype.val ∘ trueAt n := funext eq
    refine ⟨⟨_,t.symm ▸ lists_inV.mp h⟩,?_⟩
    rintro f ⟨j,g⟩
    have size := Existential.size_of_inj g
    rw [eq,eq,r,r,Ordinal.card_toZFSet,Ordinal.card_toZFSet,card_ord,card_ord] at size
    exact (strict (Nat.lt_succ_self j.val)).not_ge size

def Power (a P : ZFSet.{0}) := ∀ x, x ∈ P ↔ Subset belongs x a

theorem power_iff (a P : ZFSet.{0}) : Power a P ↔ P = a.powerset := by
  exact ⟨fun h => ZFSet.ext fun x => (h x).trans ZFSet.mem_powerset.symm,
    by rintro rfl x; exact ZFSet.mem_powerset⟩

def SameSize (a b : ZFSet.{0}) :=
  (∃ f, Inj belongs a b f) ∧ ∃ g, Inj belongs b a g

theorem same_size_iff (a b : ZFSet.{0}) : SameSize a b ↔ a.card = b.card := by
  rw [SameSize,inject_iff,inject_iff,le_antisymm_iff]

/-- This is a statement in Lean about ZF sets. The antecedent and
conclusion below use actual membership tests for the disputed objects. -/
theorem membership_plateau (h : 3 ≤ n) (a : Fin (n+1) → ZFSet.{0})
    (cards : Cardinals a) (H : ZFSet.{0})
    (domain : ∀ x, x ∈ H ↔ MemberH (a ⟨n-1,by omega⟩) x)
    (sat : (sigma n h).relative.eval belongs (fun _ => H))
    (i : Fin n) (P : ZFSet.{0}) (power : Power (a i.castSucc) P) :
    SameSize P (a (Fin.last n)) := by
  have eq := (cardinals_iff _).mp cards
  simp only [eq] at domain power ⊢
  have he := identify (n-1) domain
  subst H
  rw [same_size_iff,(power_iff ..).mp power]
  exact set_plateau n h sat i.val i.isLt

end Continuum.FiniteHeight.Unified
