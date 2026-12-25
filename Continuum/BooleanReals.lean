import Continuum.InternalBound
import Flypitch4.Zfc

/-! # The Cohen real names belong to the internal power set of omega -/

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

section
variable [OrderTop P]

theorem numeral_ground (inf : ℵ₀ ≤ κ) (n : ℕ) (p : P) :
    ((numeral inf P n).interpretation =ᴮ ground P n).atCond p := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    rw [numeral,interpretation,eq_iff_subset_subset,subset_unfold,subset_unfold',inf_at]
    constructor
    · rw [all_at]
      intro i
      change Fin n at i
      apply (imp_at ..).mpr
      intro q _ _
      apply (mem_ground ..).mpr
      exact fun r _ => ⟨r,le_rfl,i.val,Nat.cast_lt.mpr i.isLt,ih _ i.isLt r⟩
    · rw [all_at]
      intro y
      apply (imp_at ..).mpr
      intro q _ hy
      rw [raw_member]
      intro r rq
      obtain ⟨s,sr,b,lt,e⟩ := (mem_ground ..).mp hy r rq
      obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp (lt.trans (Ordinal.natCast_lt_omega0 _))
      have mn : m < n := Nat.cast_lt.mp lt
      let i : Fin n := ⟨m,mn⟩
      exact ⟨s,sr,i,(show (cone (⊤ : P)).atCond s from fun t _ => ⟨t,le_rfl,le_top⟩),eq_trans e (eq_flip (ih m mn s))⟩
end

variable {I : Type}
open Cohen

theorem is_real (inf : ℵ₀ ≤ κ) (i : I) (p : AddReals I) :
    ((realName inf i).interpretation ∈ᴮ bv_powerset bSet.omega).atCond p := by
  rw [← le_cone,mem_powerset_iff,le_cone,realName,interpretation,subset_unfold,all_at]
  intro n
  change ℕ at n
  apply (imp_at ..).mpr
  intro q _ _
  have lt : (n : Ordinal.{0}) < (ℵ₀).ord := ord_aleph0.symm ▸ Ordinal.natCast_lt_omega0 n
  exact mem_subst (eq_flip (numeral_ground inf n q)) (eq_flip (omega_is_ground q))
    (mem_lt lt q)

theorem many (p : AddReals I) {m : ℕ} (h : forcedAt p (atMost m)) : #I ≤ aleph m := by
  let inf := aleph0_le_aleph (m : Ordinal.{0})
  refine atMost_bound (cohen_ccc I) h (fun i : I => (realName inf i).interpretation)
    (fun i => is_real inf i p) ?_
  intro i j q _ eq
  by_contra ne
  exact different inf ne q ((same_value ..).mp eq)

end Internal

end Continuum.SmallName
end
