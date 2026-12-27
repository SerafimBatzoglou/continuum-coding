import SingularFirstCut
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.First
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open SmallName Internal Value
open FiniteHeight.Template.Boolean (inj inj_subst inj_witness lists list_truth)
open SingularProduct.Moving (Relative)
open SingularProduct.Moving.Bound (onto)
variable {P Q : Type} [Preorder P] [Preorder Q] {μ : Cardinal.{0}}
    {p : P} {β γ : Ordinal.{0}}

variable [Nonempty P] {x y : Obj P}
theorem boundedSubst (e : (x =ᴮ y).atCond p) (h : (boundedValue x).atCond p) :
    (boundedValue y).atCond p := by
  apply (some_at ..).mpr
  intro q l
  obtain ⟨r,d,w,t⟩ := (some_at ..).mp h q l
  refine ⟨r,d,w,truth_subst _ t ?_⟩
  rintro (_|_)
  · exact Value.down _ (d.trans l) e
  · exact eq_refl _ _

theorem limitSubst (e : (x =ᴮ y).atCond p) (h : (limitValue x).atCond p) :
    (limitValue y).atCond p := by
  refine ⟨?_,mem_subst (eq_refl _ _) e h.2.1,?_⟩
  · have z := h.1
    have j : truth (Language.Matrix.ordinal ()) (fun _ => x) = ordinalValue x := truth_ordinal ..
    rw [← j] at z
    have w : (truth (Language.Matrix.ordinal ()) (fun _ => y)).atCond p :=
      truth_subst _ z (fun _ => e)
    rw [truth_ordinal] at w
    exact w
  exact fun q l a => h.2.2 q l (boundedSubst (eq_flip (Value.down _ l e)) a)

theorem identify (fl : FirstLimit P κ) (h : High P κ) (big : ℵ₀ < κ) (x : Obj P) :
    firstValue x = (x =ᴮ ground P κ.ord) := by
  apply Value.ext
  intro p
  constructor
  · intro a
    apply Value.regular
    intro q l
    obtain ⟨r,d,β,e⟩ := Iteration.Prescribe.decide_ordinal x q
      ((Internal.ordinal_iff ..).mp (Value.down _ l a.1.1))
    rcases lt_trichotomy β κ.ord with k|k|k
    · exact (below fl big.le (mem_subst (eq_flip e) (eq_refl _ _) (mem_lt k r))
        (Value.down _ (d.trans l) a.1)).elim
    · exact ⟨r,d,k ▸ e⟩
    · have no := (imp_at ..).mp ((all_at ..).mp a.2 (ground P κ.ord)) r (d.trans l)
        (mem_subst (eq_refl _ _) (eq_flip e) (mem_lt k r))
      exact (no r le_rfl (above h big r)).elim
  · intro e
    refine ⟨limitSubst (eq_flip e) (above h big p),?_⟩
    apply (all_at ..).mpr
    intro y
    apply (imp_at ..).mpr
    intro q l m r d u
    exact below fl big.le (mem_subst (eq_refl _ _) (Value.down _ (d.trans l) e)
      (Value.down _ d m)) u

end Singular.Wide.First
end
