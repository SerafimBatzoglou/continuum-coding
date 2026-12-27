import SingularOrigin
import Continuum.HereditaryDomain
noncomputable section
open scoped Flypitch bSet
namespace Singular.ForcedOrders
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Transfinite Absolute SingularProduct BooleanTest.Game
open FiniteHeight.Template.Boolean (truth_sub small_mono read_vec give_vec)
open Ordinal
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z : Obj P} {T : Trees} [Nonempty (Visible T)]

def emptyN (P : Type) [Preorder P] [Nonempty P] := name P ∅
def chooseM (full : Bool) : Language.Matrix Slot :=
  let sub := Language.Matrix.subset Slot.x Slot.b
  if full then Language.Matrix.eq .w .x
    else (sub.and (.eq .w .x)).or (sub.neg.and (.eq .w .k))

def passes (full : Bool) (y x : Obj P) :=
  truth (chooseM full) (slots (emptyN P) (topSet P ω) y x)

theorem full_iff : passes true y x = (x =ᴮ y) := rfl
theorem power_iff : passes false y x =
    (powerDomain ω y ⊓ (x =ᴮ y)) ⊔ ((powerDomain ω y)ᶜ ⊓ (x =ᴮ emptyN P)) := by
  simp only [passes,chooseM,Bool.false_eq_true,ite_false,truth_or,t_and,t_neg,truth_sub,t_eq]
  rfl

theorem whenIn (h : (powerDomain ω y).atCond p) :
    (passes false y x).atCond p ↔ (x =ᴮ y).atCond p := by
  rw [power_iff]
  refine ⟨fun u => ?_,fun g => left_at ⟨h,g⟩⟩
  apply Value.regular
  intro q l
  obtain ⟨s,k,b|b⟩ := chooseSide (Value.down _ l u)
  · exact ⟨s,k,b.2⟩
  exact (b.1 s le_rfl (Value.down _ (k.trans l) h)).elim

theorem whenOut (h : (powerDomain ω y)ᶜ.atCond p) :
    (passes false y x).atCond p ↔ (x =ᴮ emptyN P).atCond p := by
  rw [power_iff]
  refine ⟨fun u => ?_,fun g => right_at ⟨h,g⟩⟩
  apply Value.regular
  intro q l
  obtain ⟨s,k,b|b⟩ := chooseSide (Value.down _ l u)
  · exact (h s (k.trans l) b.1).elim
  exact ⟨s,k,b.2⟩

theorem fixed (u : (powerDomain ω y).atCond p) (full : Bool) :
    (passes full y x).atCond p ↔ (x =ᴮ y).atCond p := by
  cases full
  · exact whenIn u
  · rfl

theorem same {full : Bool} (m : (passes full z x).atCond p) (n : (passes full z y).atCond p) :
    (x =ᴮ y).atCond p := by
  cases full
  · apply Value.regular
    intro q l
    obtain ⟨s,k,h|h⟩ := Value.casesAt (powerDomain ω z) q
    · exact ⟨s,k,eq_trans ((whenIn h).mp (Value.down _ (k.trans l) m))
        (eq_flip ((whenIn h).mp (Value.down _ (k.trans l) n)))⟩
    exact ⟨s,k,eq_trans ((whenOut h).mp (Value.down _ (k.trans l) m))
      (eq_flip ((whenOut h).mp (Value.down _ (k.trans l) n)))⟩
  · exact eq_trans m (eq_flip n)

theorem changeOutput {full : Bool} (m : (passes full z x).atCond p) (e : (x =ᴮ y).atCond p) :
    (passes full z y).atCond p := by
  apply truth_subst _ m
  rintro (_|_|_|_) <;> first | exact e | exact eq_refl _ _

theorem powerChange (m : (powerDomain ω x).atCond p) (e : (x =ᴮ y).atCond p) :
    (powerDomain ω y).atCond p := by
  rw [powerDomain,bSet.subset_unfold',all_at] at m ⊢
  intro t
  exact (imp_at ..).mpr fun q l h => (imp_at ..).mp (m t) q l
    (mem_subst (eq_refl _ _) (eq_flip (Value.down _ l e)) h)

theorem emptyIn (p : P) : (powerDomain ω (emptyN P)).atCond p := by
  rw [powerDomain,bSet.subset_unfold',all_at]
  intro t
  apply (imp_at ..).mpr
  intro q _ h
  obtain ⟨_,_,u,m,_⟩ := (name_mem ..).mp h q le_rfl
  exact (ZFSet.notMem_empty u m).elim

theorem powerValid (m : (passes false z x).atCond p) : (powerDomain ω x).atCond p := by
  rw [power_iff] at m
  apply Value.regular
  intro q l
  obtain ⟨s,k,h|h⟩ := chooseSide (Value.down _ l m)
  · exact ⟨s,k,powerChange h.1 (eq_flip h.2)⟩
  · exact ⟨s,k,powerChange (emptyIn _) (eq_flip h.2)⟩

theorem provide (full : Bool) (n : Packed K z) (p : P) :
    ∃ q ≤ p, ∃ y : Candidates K P, (passes full z y.val).atCond q := by
  cases full
  · obtain ⟨q,l,h|h⟩ := Value.casesAt (powerDomain ω z) p
    · exact ⟨q,l,⟨z,n⟩,(whenIn h).mpr (eq_refl _ _)⟩
    have inf : ℵ₀ ≤ K := aleph0_le_aleph _
    exact ⟨q,l,⟨emptyN P,packed inf (smallEmpty inf)⟩,(whenOut h).mpr (eq_refl _ _)⟩
  · exact ⟨p,le_rfl,⟨z,n⟩,eq_refl _ _⟩

theorem domainEqH (cap : Collects K P) (x : Obj P) :
    hereditary (aleph (ω+1)) x = x ∈ᴮ SmallName.domain K P := by
  rw [← small_eq (aleph0_le_aleph _) cap,hereditary,← succ_aleph]
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun l => small_mono (Order.lt_succ_iff.mp l)
  · exact le_iSup_of_le _ (le_iSup_of_le (Order.lt_succ _) le_rfl)

end Singular.ForcedOrders
end
