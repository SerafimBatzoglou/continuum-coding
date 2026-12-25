import Continuum.InternalSize
import Flypitch4.Zfc

/-! # A first-order formula defining the hereditary domain in the Boolean universe -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

namespace Internal
open Fol
variable {n : ℕ}

/-- At two specified variables x and k, x belongs to a transitive set z whose members
are all assigned indices below k, with no index assigned to two different members.
Only this surrounding definition of H uses the ordered pair symbol. -/
def predicate (x k : Fin n) : bounded_formula L_ZFC n :=
  bd_ex <| bd_ex <| bd_and (mem' (bd_var x.succ.succ) (bd_var 1)) <|
    bd_and (bd_all <| bd_all <| bd_imp
      (bd_and (mem' (bd_var 1) (bd_var 3)) (mem' (bd_var 0) (bd_var 1)))
      (mem' (bd_var 0) (bd_var 3))) <|
    bd_and (bd_all <| bd_imp (mem' (bd_var 0) (bd_var 2)) <|
      bd_ex <| bd_and (mem' (bd_var 0) (bd_var k.succ.succ.succ.succ))
        (mem' (pair' (bd_var 1) (bd_var 0)) (bd_var 2))) <|
    bd_all <| bd_all <| bd_all <| bd_imp
      (mem' (bd_var 0) (bd_var k.succ.succ.succ.succ.succ)) <|
    bd_imp (bd_and (mem' (bd_var 2) (bd_var 4)) <|
      bd_and (mem' (bd_var 1) (bd_var 4)) <|
      bd_and (mem' (pair' (bd_var 2) (bd_var 0)) (bd_var 3))
             (mem' (pair' (bd_var 1) (bd_var 0)) (bd_var 3)))
      (bd_equal (bd_var 2) (bd_var 1))

abbrev get (v : Translate.Env P n) (i : Fin n) : Obj P := v.nth i.val i.isLt

theorem predicate_eq (v : Translate.Env P n) (x k : Fin n) :
    boolean_realize_bounded_formula v (predicate x k) DVec.nil =
    small (get v x) (get v k) := by
  simp only [predicate,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula,boolean_realize_bounded_term,V_forall,V_exists,V_eq]
  rfl

def isDomain (h k : Fin n) : bounded_formula L_ZFC n :=
  bd_and
    (bd_all (bd_imp (mem' (bd_var 0) (bd_var h.succ)) (predicate 0 k.succ)))
    (bd_all (bd_imp (predicate 0 k.succ) (mem' (bd_var 0) (bd_var h.succ))))

theorem isDomain_eq (inf : ℵ₀ ≤ κ) (cap : Collects κ P)
    (v : Translate.Env P n) (h k : Fin n) (hk : get v k = ground P κ.ord) :
    boolean_realize_bounded_formula v (isDomain h k) DVec.nil =
    get v h =ᴮ domain κ P := by
  rw [isDomain,boolean_realize_bounded_formula_and,eq_iff_subset_subset,
    subset_unfold',subset_unfold']
  congr 1
  · rw [boolean_realize_bounded_formula]
    apply iInf_congr
    intro x
    rw [boolean_realize_bounded_formula,predicate_eq]
    change (x ∈ᴮ get v h ⟹ small x (get v k)) = _
    erw [hk,small_eq inf cap x]
  · rw [boolean_realize_bounded_formula]
    apply iInf_congr
    intro x
    rw [boolean_realize_bounded_formula,predicate_eq]
    change (small x (get v k) ⟹ x ∈ᴮ get v h) = _
    erw [hk,small_eq inf cap x]

end Internal

end Continuum.SmallName
end
