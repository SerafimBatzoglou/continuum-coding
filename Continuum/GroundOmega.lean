import Continuum.OrdinalClass
import Flypitch4.Zfc

/-! # The named natural numbers agree with the first infinite initial ordinal -/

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

theorem mk_nat (n : ℕ) :
    PSet.Equiv (PSet.ordinalMk (n : Ordinal.{0})) (PSet.ofNat.{0} n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact PSet.ordinalMk_zero_equiv
  | succ n ih =>
    rw [Nat.cast_succ,← Order.succ_eq_add_one,PSet.ofNat_succ]
    apply PSet.ordinalMk_succ_equiv.trans
    apply PSet.equiv_iff_mem.mpr
    intro w
    rw [PSet.succ_ord,PSet.succ_ord,PSet.mem_insert_iff,PSet.mem_insert_iff]
    exact or_congr ⟨fun e => e.trans ih,fun e => e.trans ih.symm⟩ (PSet.Mem.congr_right ih)

theorem mk_omega :
    PSet.Equiv (PSet.ordinalMk ((ℵ₀).ord : Ordinal.{0})) PSet.omega.{0} := by
  rw [ord_aleph0,PSet.ordinalMk_eq_def,PSet.omega,PSet.Equiv]
  constructor
  · intro i
    obtain ⟨n,eq⟩ := Ordinal.lt_omega0.mp i.toOrd.property
    exact ⟨⟨n⟩,by rw [eq]; exact mk_nat n⟩
  · intro i
    refine ⟨Ordinal.ToType.mk ⟨i.down,Ordinal.natCast_lt_omega0 _⟩,?_⟩
    simpa only [Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using mk_nat i.down

theorem omega_is_ground (p : P) : (bSet.omega =ᴮ ground P (ℵ₀).ord).atCond p := by
  apply eq_flip
  unfold ground bSet.omega
  erw [check_bv_eq_top_of_equiv mk_omega]
  trivial

theorem zero_value (x : Obj P) : (x =ᴮ bSet.omega) = (x =ᴮ ground P (ℵ₀).ord) :=
  Value.ext fun r => ⟨fun h => eq_trans h (omega_is_ground r),
    fun h => eq_trans h (eq_flip (omega_is_ground r))⟩

end Internal

end Continuum.SmallName
end
