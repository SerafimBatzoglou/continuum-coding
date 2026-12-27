import SingularWideFresh
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Tickets
open Continuum SmallName Internal Language Value Cardinal Godel
open SingularProduct.Moving (Tag Scale Wiring Columns Stage Book signed select Sep)
open Recipe (decision demand fires activeM activeAt unfoldFires joinEmpty joinOne joinTwo)
variable {κ : Cardinal.{0}} {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {R : Type} [Preorder R] {σ : Wiring κ R (Columns κ)}
    {α : Type} {U B D : Z}

open Read Shared BoolSet
open SingularProduct.Moving (Result)
open SmallName.Compiled (t_eq t_neg)
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem)
variable [Nonempty (Stage S T σ)] {I J : Type} {p : Stage S T σ}

variable {u : Zone κ} {P : Type} [Preorder P] [Nonempty P]
theorem compareAt (c : Literal u S T σ)
    (k m a x y : α) (v : α → Obj (Stage S T σ))
    (ek : v k = Zone.domain κ (Stage S T σ)) (em : v m = name (Stage S T σ) (site κ))
    (ea : v a = bookName S T σ) (p : Stage S T σ) :
    (truth (comparison queries k m a x y) v).atCond p := by
  rw [comparison,t_and,inf_at,(c _).2 _ _ _ _ _ ek em,ea,truth_imp,imp_at,t_and,t_eq]
  refine ⟨eq_refl _ _,fun q _ h => ?_⟩
  exact eq_trans (((c _).2 _ _ _ _ _ ek em q).mp h.1)
    (eq_flip (((c _).2 _ _ _ _ _ ek em q).mp h.2))

theorem mark (inf : ℵ₀ ≤ κ) :
    ∃ t : Z, Height.At (Order.succ κ) t ∧ run marker ∅ κ.ord.toZFSet (site κ) t := by
  have o : κ.ord.toZFSet.IsOrdinal := ZFSet.isOrdinal_toZFSet _
  have cap : Height.At (Order.succ κ) κ.ord.toZFSet := smallOrd inf o ((Ordinal.card_toZFSet _).trans (card_ord κ)).le
  obtain ⟨M,t,e,c⟩ := smallTrace inf ⟨∅,smallEmpty inf⟩ ⟨_,cap⟩ o
  refine ⟨t.val,t.property,?_⟩
  simp only [run,marker,Code.empty,Language.Matrix.eval_and,Language.Matrix.eval_all,
    Language.Matrix.eval_neg,Language.Matrix.eval_eq,not_true_eq_false,belongs,slots,
    empty_iff,checkEval]
  have eq : M.val = site κ := e
  exact ⟨trivial,o,eq ▸ c⟩

theorem markerAt {t : Z} (h : run marker ∅ κ.ord.toZFSet (site κ) t) (p : P) :
    (truth marker (slots (name P ∅) (Zone.domain κ P) (name P (site κ)) (name P t))).atCond p := by
  have u : (truth marker (slots (name P ∅) (name P κ.ord.toZFSet) (name P (site κ))
      (name P t))).atCond p := by
    rw [groundTest]
    exact h
  apply truth_subst _ u
  intro i
  cases i
  · exact eq_refl _ _
  · exact eq_flip (Zone.domainEq p)
  · exact eq_refl _ _
  · exact eq_refl _ _

theorem jointAt (F : Language.Matrix Slot) (c : Literal u S T σ)
    (k m a x y w : α) (v : α → Obj (Stage S T σ))
    (ek : v k = Zone.domain κ (Stage S T σ)) (em : v m = name (Stage S T σ) (site κ))
    (ea : v a = bookName S T σ) (p : Stage S T σ) (t : Z) (h : Obj (Stage S T σ))
    (cert : run marker ∅ κ.ord.toZFSet (site κ) t)
    (hc : (truth F (slots (bookName S T σ) (v x) (v x) h)).atCond p)
    (u : (name (Stage S T σ) ∅ ∈ᴮ v w).atCond p)
    (s : (name (Stage S T σ) t ∈ᴮ v w).atCond p)
    (r : (h ∈ᴮ v w).atCond p) :
    (truth (joint queries F k m a x y w) v).atCond p := by
  unfold Shared.joint
  refine witnessAt _ _ _ _ u (witnessAt _ _ _ _ s (witnessAt _ _ _ _ r ?_))
  rw [t_and,t_and,inf_at,inf_at,applied,applied]
  refine ⟨?_,?_,?_⟩
  · simp only [add_none,add_some,ek,em]
    exact markerAt cert p
  · apply compareAt c <;> assumption
  · simp only [add_none,add_some,ea]
    exact hc


end Singular.Wide.Tickets
end
