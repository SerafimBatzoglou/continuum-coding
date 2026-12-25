import Continuum.GroundOmega
import Flypitch4.Zfc

/-! # Quantifying ordinal bounds by their first-order definitions -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

namespace Internal
variable {a b : Ordinal.{0}}
open Fol
variable {n : ℕ}

abbrev evalF (v : Translate.Env P n) (f : bounded_formula L_ZFC n) : Value P :=
  boolean_realize_bounded_formula v f DVec.nil

theorem select (v : Translate.Env P n) (x : Obj P)
    (f g : bounded_formula L_ZFC (n+1))
    (h : ∀ y : Obj P, evalF (P := P) (DVec.cons y v) f = y =ᴮ x) :
    evalF v (bd_ex (bd_and f g)) = evalF (P := P) (DVec.cons x v) g := by
  unfold evalF at *
  rw [boolean_realize_bounded_formula_ex,V_exists]
  apply le_antisymm
  · apply iSup_le
    intro y
    erw [boolean_realize_bounded_formula_and,h y]
    apply le_trans _ (boolean_realize_bounded_formula_congr (S := _root_.V (Value P))
      ⟨x⟩ (DVec.cons y v) (DVec.cons x v) g DVec.nil)
    apply inf_le_inf_right
    apply le_iInf
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_rfl
    · change (y =ᴮ x) ≤ (get v j =ᴮ get v j)
      rw [bv_eq_refl]
      exact le_top
  · apply le_iSup_of_le x
    erw [boolean_realize_bounded_formula_and,h x,bv_eq_refl,top_inf_eq]

def transitiveF (x : Fin n) : bounded_formula L_ZFC n :=
  bd_all (bd_all (bd_imp
    (bd_and (mem' (bd_var 1) (bd_var x.succ.succ)) (mem' (bd_var 0) (bd_var 1)))
    (mem' (bd_var 0) (bd_var x.succ.succ))))

def ordinalF (x : Fin n) : bounded_formula L_ZFC n :=
  bd_and (transitiveF x)
    (bd_all (bd_imp (mem' (bd_var 0) (bd_var x.succ)) (transitiveF 0)))

theorem ordinalF_eq (v : Translate.Env P n) (x : Fin n) :
    evalF v (ordinalF x) = ordinalValue (get v x) := by
  simp only [evalF,ordinalF,transitiveF,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula,V_forall]
  rfl

end Internal

end Continuum.SmallName
end
