import Continuum.InternalDomain
import Flypitch4.Zfc

/-! # First-order satisfaction on the internally specified H and transfer to larger Cohen products -/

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

variable {U E : Type} [Fintype U] [Fintype E] {n : ℕ}

/-- The free variable k in the surrounding language specifies the ordinal bound.
The relativized sentence has no parameters. -/
def claim (φ : PiTwo U E) (k : Fin n) : bounded_formula L_ZFC n :=
  bd_ex (bd_and (isDomain 0 k.succ) (Translate.encode φ.relative (fun _ => 0)))

theorem claim_eq (inf : ℵ₀ ≤ κ) (cap : Collects κ P)
    (v : Translate.Env P n) (k : Fin n) (hk : get v k = ground P κ.ord) (φ : PiTwo U E) :
    boolean_realize_bounded_formula v (claim φ k) DVec.nil =
      truth φ.relative (fun _ => domain κ P) := by
  have step (h : Obj P) :
      boolean_realize_bounded_formula (S := _root_.V (Value P)) (DVec.cons h v)
        (bd_and (isDomain 0 k.succ) (Translate.encode φ.relative (fun _ => 0))) DVec.nil =
      (h =ᴮ domain κ P) ⊓ truth φ.relative (fun _ => h) := by
    rw [boolean_realize_bounded_formula_and]
    erw [isDomain_eq inf cap (DVec.cons h v) 0 k.succ hk,Translate.encode_eq]
    rfl
  rw [claim,boolean_realize_bounded_formula_ex,V_exists]
  simp only [step]
  apply le_antisymm
  · refine iSup_le fun h r hr => ?_
    exact truth_subst φ.relative hr.2 (fun _ => hr.1)
  · refine le_iSup_of_le (domain κ P) ?_
    rw [bv_eq_refl,top_inf_eq]

def holds (κ : Cardinal.{0}) (p : P) (φ : PiTwo U E) :=
  cone p ≤ boolean_realize_bounded_formula (S := _root_.V (Value P))
    (DVec.cons (ground P κ.ord) DVec.nil) (claim φ 0) DVec.nil

theorem holds_iff (inf : ℵ₀ ≤ κ) (ccc : CCC P) (p : P) (φ : PiTwo U E) :
    holds κ p φ ↔ forces κ p φ := by
  unfold holds
  erw [claim_eq inf (ccc.collects inf) _ 0 rfl]
  exact le_cone.trans (domain_iff κ p φ)

theorem transfer {I J : Type} (inf : ℵ₀ ≤ κ) (large : κ ≤ #I) (e : I ↪ J)
    {p : Cohen.AddReals I} (φ : PiTwo U E) (h : holds κ p φ) :
    holds κ (Cohen.push (e.prodMap (Function.Embedding.refl ℕ)) p) φ :=
  (holds_iff inf (cohen_ccc J) _ φ).mpr
    (add_reals inf large e ((holds_iff inf (cohen_ccc I) p φ).mp h))

end Internal

end Continuum.SmallName
end
