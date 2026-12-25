import Continuum.OrdinalSyntax
import Flypitch4.Zfc

/-! # Computing the internal successor-cardinal formula in every ccc Boolean extension -/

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

/-- The next initial ordinal consists exactly of the ordinals hereditarily of size ≤ k. -/
def nextF (x k : Fin n) : bounded_formula L_ZFC n :=
  let body := bd_and (ordinalF 0) (predicate 0 k.succ)
  let member := mem' (bd_var 0) (bd_var x.succ)
  bd_and (bd_all (bd_imp member body)) (bd_all (bd_imp body member))

theorem nextF_of {μ : Cardinal.{0}} (size : ∀ y : Obj P,
    ordinalValue y ⊓ small y (ground P κ.ord) = y ∈ᴮ ground P μ.ord)
    (v : Translate.Env P n) (x k : Fin n) (hk : get v k = ground P κ.ord) :
    evalF v (nextF x k) = get v x =ᴮ ground P μ.ord := by
  have key (y : Obj P) :
      evalF (P := P) (DVec.cons y v) (bd_and (ordinalF 0) (predicate 0 k.succ)) =
      y ∈ᴮ ground P μ.ord := by
    unfold evalF
    rw [boolean_realize_bounded_formula_and,predicate_eq]
    change evalF (P := P) (DVec.cons y v) (ordinalF 0) ⊓ small y (get v k) = _
    rw [ordinalF_eq,hk]
    exact size y
  unfold evalF at *
  rw [nextF,boolean_realize_bounded_formula_and,eq_iff_subset_subset,
    subset_unfold',subset_unfold']
  congr 1
  · rw [boolean_realize_bounded_formula]
    apply iInf_congr
    intro y
    erw [boolean_realize_bounded_formula,key y]
    rfl
  · rw [boolean_realize_bounded_formula]
    apply iInf_congr
    intro y
    erw [boolean_realize_bounded_formula,key y]
    rfl

theorem nextF_eq (inf : ℵ₀ ≤ κ) (ccc : CCC P)
    (v : Translate.Env P n) (x k : Fin n) (hk : get v k = ground P κ.ord) :
    evalF v (nextF x k) = get v x =ᴮ ground P (Order.succ κ).ord :=
  nextF_of (succ_eq inf (ccc.collects inf)) v x k hk

def level : (m : ℕ) → {n : ℕ} → Fin n → bounded_formula L_ZFC n
  | 0, _, x => bd_equal (bd_var x) ω'
  | m+1, _, x => bd_ex (bd_and (level m 0) (nextF x.succ 0))

theorem level_of (m : ℕ) (size : ∀ i : ℕ, i < m → ∀ y : Obj P,
    ordinalValue y ⊓ small y (ground P (aleph i).ord) =
      y ∈ᴮ ground P (Order.succ (aleph i)).ord) (v : Translate.Env P n) (x : Fin n) :
    evalF v (level m x) = get v x =ᴮ ground P (aleph m).ord := by
  induction m generalizing n with
  | zero =>
    rw [level,Nat.cast_zero,aleph_zero]
    exact zero_value (get v x)
  | succ m ih =>
    rw [level,Nat.cast_succ,← succ_aleph]
    rw [select v (ground P (aleph m).ord) _ _ (fun y => ih (fun i l => size i (Nat.lt_succ_of_lt l)) (DVec.cons y v) 0)]
    exact nextF_of (size m (Nat.lt_succ_self _)) _ _ _ rfl

theorem level_eq (ccc : CCC P) (v : Translate.Env P n) (x : Fin n) (m : ℕ) :
    evalF v (level m x) = get v x =ᴮ ground P (aleph m).ord :=
  level_of m (fun i _ => succ_eq (aleph0_le_aleph i) (ccc.collects (aleph0_le_aleph i))) v x

end Internal

end Continuum.SmallName
end
