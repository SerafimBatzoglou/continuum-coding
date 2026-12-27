import SingularShared
import SingularValid
noncomputable section
open scoped Flypitch bSet
namespace Singular.BoolSet
open Continuum SmallName Internal Language Value Cardinal Godel SingularProduct Read Shared
open Language.Matrix (add add_none add_some)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p : P}
  {Q : Queries} {T : Trees} [Nonempty (Visible T)]

theorem compareAt (c : Catalogue Q T) (d : DecisionPattern T)
    (k m a x y : α) (v : α → Obj (Visible T))
    (ek : v k = domain (Visible T)) (em : v m = name (Visible T) (site K))
    (ea : v a = record T) (p : Visible T) :
    (truth (comparison Q k m a x y) v).atCond p := by
  rw [comparison,t_and,inf_at,literal c d _ _ _ _ ek em,ea,truth_imp,imp_at,t_and,t_eq]
  refine ⟨eq_refl _ _,fun q _ h => ?_⟩
  exact eq_trans ((literal c d _ _ _ _ ek em q).mp h.1)
    (eq_flip ((literal c d _ _ _ _ ek em q).mp h.2))

theorem mark :
    ∃ t : Z, Height.At (Order.succ K) t ∧ run marker ∅ top.val (site K) t := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  have o : top.val.IsOrdinal := ZFSet.isOrdinal_toZFSet _
  have cap : Height.At (Order.succ K) top.val := by rw [← height]; exact top.property
  obtain ⟨M,t,e,c⟩ := smallTrace inf ⟨∅,smallEmpty inf⟩ ⟨_,cap⟩ o
  refine ⟨t.val,t.property,?_⟩
  simp only [run,marker,Code.empty,Language.Matrix.eval_and,Language.Matrix.eval_all,
    Language.Matrix.eval_neg,Language.Matrix.eval_eq,not_true_eq_false,belongs,slots,
    empty_iff,checkEval]
  have eq : M.val = site K := e
  exact ⟨trivial,o,eq ▸ c⟩

theorem markerAt {t : Z} (h : run marker ∅ top.val (site K) t) (p : P) :
    (truth marker (slots (name P ∅) (domain P) (name P (site K)) (name P t))).atCond p := by
  have u : (truth marker (slots (name P ∅) (name P top.val) (name P (site K))
      (name P t))).atCond p := by
    rw [groundTest]
    exact h
  apply truth_subst _ u
  intro i
  cases i
  · exact eq_refl _ _
  · exact eq_flip (domainEq p)
  · exact eq_refl _ _
  · exact eq_refl _ _

theorem witnessAt (i : α) (f : Language.Matrix (Option α)) (v : α → Obj P) (x : Obj P)
    (mem : (x ∈ᴮ v i).atCond p) (h : (truth f (add v x)).atCond p) :
    (truth (Language.Matrix.ex i f) v).atCond p := by
  rw [truth_exists]
  exact (le_iSup (fun y : Obj P => (y ∈ᴮ v i) ⊓ truth f (add v y)) x) p ⟨mem,h⟩

theorem jointAt (R : Language.Matrix Slot) (c : Catalogue Q T) (d : DecisionPattern T)
    (k m a x y w : α) (v : α → Obj (Visible T))
    (ek : v k = domain (Visible T)) (em : v m = name (Visible T) (site K))
    (ea : v a = record T) (p : Visible T) (t : Z) (h : Obj (Visible T))
    (cert : run marker ∅ top.val (site K) t)
    (hc : (truth R (slots (record T) (v x) (v x) h)).atCond p)
    (u : (name (Visible T) ∅ ∈ᴮ v w).atCond p)
    (s : (name (Visible T) t ∈ᴮ v w).atCond p)
    (r : (h ∈ᴮ v w).atCond p) :
    (truth (joint Q R k m a x y w) v).atCond p := by
  unfold Shared.joint
  refine witnessAt _ _ _ _ u (witnessAt _ _ _ _ s (witnessAt _ _ _ _ r ?_))
  rw [t_and,t_and,inf_at,inf_at,applied,applied]
  refine ⟨?_,?_,?_⟩
  · simp only [add_none,add_some,ek,em]
    exact markerAt cert p
  · apply compareAt c d <;> assumption
  · simp only [add_none,add_some,ea]
    exact hc

end Singular.BoolSet
end
