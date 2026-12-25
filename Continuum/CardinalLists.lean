module

public import Continuum.FiniteHeight

/-!
# Finite sequences of cardinal candidates

The no-escape argument runs upwards in H. For use in existential
definitions, the exact same lists with only the last cardinal fixed
also determine the earlier entries, even for arbitrary ambient sets.
-/

@[expose] public section
namespace Continuum.FiniteHeight
open Cardinal Ordinal Language Language.Checks

variable {m : ℕ} {W : Type 1}

structure Lists (r : W → W → Prop) (a : Fin (m+1) → W) (l : Fin m → W) : Prop where
  first : Omega r (a 0)
  next : ∀ j : Fin m, Ord r (a j.succ) ∧ r (a j.castSucc) (a j.succ) ∧
    ListOf r (a j.succ) (a j.castSucc) (l j)

def Escape (r : W → W → Prop) (a : Fin (m+1) → W) (f : W) :=
  ∃ j : Fin m, Inj r (a j.succ) (a j.castSucc) f

noncomputable def trueAt (m : ℕ) (i : Fin (m+1)) : V m :=
  actual m i.val (Nat.le_of_lt_succ i.isLt)

noncomputable def r (i : ℕ) := (base i).ord.toZFSet

theorem true_card (i : Fin (m+1)) : (trueAt m i).val.card = base i.val :=
  actual_card _ _

theorem valid : ∃ l, Lists mem (trueAt m) l ∧ ∀ f, ¬ Escape mem (trueAt m) f := by
  have localList (i : Fin m) : ∃ l,
      ListOf mem (trueAt m i.succ) (trueAt m i.castSucc) l := by
    apply (list_iff _ _).mpr
    intro x hx
    obtain ⟨a,lt,eq⟩ := member_ord (s := (card_ord (base i.succ.val)).le.trans (mono i.isLt)) hx
    rw [← eq,ord_card, true_card]
    have h := lt_ord.mp lt
    change a.card < base (i.val+1) at h
    rw [← succ] at h
    exact Order.lt_succ_iff.mp h
  choose l hl using localList
  refine ⟨l, ⟨(omega_iff _).mpr rfl, fun i =>
    ⟨(ordinal_iff _).mpr (ZFSet.isOrdinal_toZFSet _),actual_mem (Nat.le_of_lt i.isLt) i.isLt (Nat.lt_succ_self _),hl i⟩⟩,?_⟩
  rintro f ⟨i,h⟩
  have b := (inj_iff _ _).mp ⟨f,h⟩
  rw [true_card,true_card] at b
  exact (strict (Nat.lt_succ_self i.val)).not_ge b

theorem identify {a : Fin (m+1) → V m} {l} (h : Lists mem a l)
    (no : ∀ f, ¬ Escape mem a f) : a = trueAt m := by
  funext i
  induction i using Fin.induction with
  | zero => exact (omega_iff _).mp h.first
  | succ j ih =>
    obtain ⟨o,_,list⟩ := h.next j
    obtain ⟨b,hb,e⟩ := ordinal_rep o
    have neg : ¬ ∃ f, Inj mem (a j.succ) (a j.castSucc) f :=
      fun ⟨f,hf⟩ => no f ⟨j,hf⟩
    have size := (list_iff _ _).mp ⟨_,list⟩
    rw [inj_iff,e,ord_card,ih,true_card] at neg
    rw [e,ih,true_card] at size
    have eq : b = (base (j.val+1)).ord := by
      rw [← succ]
      apply le_antisymm
      · by_contra! gt
        have fail := size (ord _ ((Ordinal.card_le_card gt.le).trans hb)) (mem_ord.mpr gt)
        rw [ord_card,card_ord] at fail
        exact (Order.lt_succ _).not_ge fail
      · exact ord_le.mpr (Order.succ_le_iff.mpr (not_le.mp neg))
    rw [e]
    exact Subtype.ext (congrArg Ordinal.toZFSet eq)

/-- The lists need only be collections of local injection certificates.
This also handles an untrusted ambient list with superfluous entries. -/
theorem upper {a : Fin (m+1) → ZFSet.{0}} {l} (h : Lists belongs a l) (i : Fin (m+1)) :
    ∃ o : Ordinal.{0}, o ≤ (base i.val).ord ∧ a i = o.toZFSet := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨_,le_rfl,(omega_inV _).mp h.first |>.trans ?_⟩
    exact (zero_val m).symm
  | succ j ih =>
    obtain ⟨b,le,prev⟩ := ih
    obtain ⟨o,_,list⟩ := h.next j
    have eq := (ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr o).toZFSet_rank_eq
    refine ⟨_,?_,eq.symm⟩
    by_contra! gt
    have inside : belongs (r j.succ.val) (a j.succ) := by
      rw [← eq]
      exact toZFSet_mem_toZFSet_iff.mpr gt
    obtain ⟨f,_,hf⟩ := list _ inside
    have small := Existential.size_of_inj hf
    unfold r at small
    rw [prev,card_toZFSet,card_toZFSet,card_ord] at small
    have bad := small.trans (Ordinal.card_le_card le)
    rw [card_ord] at bad
    exact (strict (Nat.lt_succ_self j.val)).not_ge bad

theorem sole {a : Fin (m+1) → ZFSet.{0}} {l} (h : Lists belongs a l)
    (top : a (Fin.last m) = r m) : ∀ i, a i = r i.val := by
  intro i
  induction i using Fin.reverseInduction with
  | last => exact top
  | cast j ih =>
    obtain ⟨b,le,e⟩ := upper h j.castSucc
    have step := (h.next j).2.2
    rw [ih] at step
    have lt : belongs (r j.val) (r j.succ.val) :=
      toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr (strict (Nat.lt_succ_self j.val)))
    obtain ⟨f,_,hf⟩ := step _ lt
    have bound := Existential.size_of_inj hf
    unfold r at bound
    rw [e,card_toZFSet,card_toZFSet,card_ord] at bound
    exact e.trans (congrArg Ordinal.toZFSet (le_antisymm le (ord_le.mpr bound)))

end Continuum.FiniteHeight
