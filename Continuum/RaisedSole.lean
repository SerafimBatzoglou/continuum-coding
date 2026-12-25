import Continuum.RaisedAnchor

/-! # Recovering the unique list using preservation at the adjusted cardinals -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

open Template Template.Boolean

variable {F : Language.Matrix (Params (n+1))}
    {B : NodeAt (n+2) → Name (Batch.height (n+1)) P}
    {a : Fin (n+2) → α} {b : Fin (n+1) → α} {v : α → Obj P}

theorem list_upper (s : Batch.Basis P n 0) (h : (truth (FiniteHeight.check a b) v).atCond p)
    (last : (v (a (Fin.last (n+1))) =ᴮ topSet P (n+1)).atCond p) (i : Fin (n+2)) :
    dense p fun q => ∃ o ≤ (Batch.height i.val).ord, (v (a i) =ᴮ ground P o).atCond q := by
  induction i using Fin.induction with
  | zero => exact fun q l => ⟨q,le_rfl,_,le_rfl,Value.down _ l (anchor_zero h last)⟩
  | succ j ih =>
    intro q l
    obtain ⟨r,k,o,le,e⟩ := ih q l
    obtain ⟨u,d,y,_,eq⟩ := list_ranks h last j.succ r (k.trans l)
    refine ⟨u,d.trans k,y,?_,eq⟩
    by_contra! gt
    rw [FiniteHeight.check,truth,inf_at,every_truth] at h
    have g := h.2 j
    rw [truth,truth_ordinal,truth,list_truth] at g
    have mem := mem_subst (eq_refl _ _) (eq_flip eq) (mem_lt gt u)
    have G := (imp_at ..).mp ((all_at ..).mp g.2.2 _) u (d.trans (k.trans l)) mem
    obtain ⟨w,z,f,_,c⟩ := (some_at ..).mp G u le_rfl
    exact no_smaller (s.levels.preserved j.val j.isLt.le)
      (le.trans_lt (ord_strictMono (Batch.height_strict (Nat.lt_succ_self _))))
      (inj_subst (eq_refl _ _) (Value.down _ (z.trans d) e) c)

theorem sole_value (s : Batch.Basis P n 0) (h : (truth (FiniteHeight.check a b) v).atCond p)
    (last : (v (a (Fin.last (n+1))) =ᴮ topSet P (n+1)).atCond p) (i : Fin (n+2)) :
    (v (a i) =ᴮ levels P (n+1) i).atCond p := by
  induction i using Fin.reverseInduction with
  | last => exact last
  | cast j ih =>
    by_cases hj : j.val = 0
    · rw [show j.castSucc = 0 from Fin.ext hj]
      exact anchor_zero h last
    have pr : Preserved P (Batch.height j.val) := by
      obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [e]
      exact s.levels.preserved u (by omega)
    apply Value.regular
    intro q l
    obtain ⟨r,k,o,bnd,e⟩ := list_upper s h last j.castSucc q l
    have mem := mem_subst (eq_refl _ _) (eq_flip ih)
      (mem_lt (ord_strictMono (Batch.height_strict (Nat.lt_succ_self j.val))) p)
    rw [FiniteHeight.check,truth,inf_at,every_truth] at h
    have g := h.2 j
    rw [truth,truth,list_truth] at g
    have u := (imp_at ..).mp ((all_at ..).mp g.2.2 _) p le_rfl mem
    obtain ⟨t,d,_,_,c⟩ := (some_at ..).mp u r (k.trans l)
    rcases bnd.eq_or_lt with eq|lt
    · rw [eq] at e
      exact ⟨r,k,e⟩
    exact False.elim (no_smaller pr lt (inj_subst (eq_refl _ _) (Value.down _ d e) c))

end Continuum.FiniteHeight.Raised
end
