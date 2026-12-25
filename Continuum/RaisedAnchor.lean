import Continuum.RaisedSentence
import Continuum.LookupBag

/-! # Bounding arbitrary proposed cardinal lists from the sole parameter K -/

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

theorem no_smaller {β : Ordinal.{0}} (pr : Preserved P μ) (lt : β < μ.ord)
    {f : Obj P} (h : (inj (ground P μ.ord) (ground P β) f).atCond p) : False := by
  obtain ⟨e⟩ : Nonempty (β.ToType ≃ Continuum.Index β.card) :=
    Cardinal.eq.mp ((mk_toType β).trans (mk_ord_toType β.card).symm)
  let F (j : Continuum.Index β.card) (i : Continuum.Index μ) :=
    bSet.pair (slot P i) (below P β (e.symm j)) ∈ᴮ f
  apply no_partial (p := p) pr (lt_ord.mp lt) F
  · have u := h.2
    simp only [functional,distinct,all_at,imp,imp_at,inf_at,and_imp] at u
    intro q l j i k x y
    exact slot_eq (u _ _ _ q l (mem_lt (e.symm j).toOrd.property q) q le_rfl
      (mem_lt i.toOrd.property q) (mem_lt k.toOrd.property q) x y)
  intro i
  apply (some_at ..).mpr
  intro q l
  have m := (imp_at ..).mp ((all_at ..).mp h.1 (slot P i)) q l (mem_lt i.toOrd.property q)
  obtain ⟨r,k,y,d,w⟩ := (some_at ..).mp m q le_rfl
  rw [ground_eq] at d
  obtain ⟨s,t,o,u⟩ := (family_mem ..).mp d r le_rfl
  refine ⟨s,t.trans k,e o,?_⟩
  rw [show F (e o) i = (bSet.pair (slot P i) (below P β o) ∈ᴮ f) by simp [F]]
  exact mem_subst (pair_of_eq (eq_refl _ _) u) (eq_refl _ _) (Value.down _ t w)

theorem list_ranks (h : (truth (FiniteHeight.check a b) v).atCond p)
    (last : (v (a (Fin.last (n+1))) =ᴮ topSet P (n+1)).atCond p) (i : Fin (n+2)) :
    dense p fun q => ∃ o ≤ (Batch.height (n+1)).ord, (v (a i) =ᴮ ground P o).atCond q := by
  induction i using Fin.reverseInduction with
  | last => exact fun q l => ⟨q,le_rfl,_,le_rfl,Value.down _ l last⟩
  | cast i ih =>
    rw [FiniteHeight.check,truth,inf_at,every_truth] at h
    intro q l
    obtain ⟨r,k,o,t,e⟩ := ih q l
    have u := mem_subst (eq_refl _ _) e (Value.down _ (k.trans l) (h.2 i).2.1)
    obtain ⟨s,d,z,g,w⟩ := (mem_ground ..).mp u r le_rfl
    exact ⟨s,d.trans k,z,g.le.trans t,w⟩

theorem anchor_zero (h : (truth (FiniteHeight.check a b) v).atCond p)
    (last : (v (a (Fin.last (n+1))) =ᴮ topSet P (n+1)).atCond p) :
    (v (a 0) =ᴮ levels P (n+1) 0).atCond p := by
  classical
  have sz := list_ranks h last 0
  rw [FiniteHeight.check,truth] at h
  apply Value.regular
  intro q l
  obtain ⟨r,k,o,bnd,e⟩ := sz q l
  let w := ground P o
  have s : Packed (width (n+1)) w := Packed.ground_packed (infinite _) _
    ((Ordinal.card_le_card bnd).trans ((card_ord _).le.trans (height_le _)))
  let u := Function.update v (a 0) w
  have eq : u (a 0) = w := Function.update_self ..
  have H : (truth (Language.Matrix.omega (a 0)) u).atCond r := by
    apply truth_subst _ (Value.down _ (k.trans l) h.1)
    intro j
    by_cases d : j = a 0
    · rw [d,eq]; exact e
    · rw [show u j = v j from Function.update_of_ne d ..]; exact eq_refl _ _
  rw [Batch.wider_omega _ _ (infinite _) (eq.symm ▸ s),eq] at H
  rw [levels,Fin.val_zero,Batch.height,ord_aleph0]
  exact ⟨r,k,eq_trans e H⟩

end Continuum.FiniteHeight.Raised
end
