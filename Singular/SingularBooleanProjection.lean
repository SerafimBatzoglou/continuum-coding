import SingularBooleanPacked
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.BooleanOrders
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Transfinite
open SingularProduct.Moving (Stage Scale Wiring Columns select Sep Result)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z} {δ : Ordinal.{0}}

open Absolute (chooseSide)
open BooleanTest.Game
open FiniteHeight.Template.Boolean (truth_sub small_mono read_vec give_vec)
open ForcedOrders (chooseM emptyN)
def passes (δ : Ordinal.{0}) (full : Bool) (y x : Obj P) :=
  truth (chooseM full) (slots (emptyN P) (topSet P δ) y x)

theorem full_iff : passes δ true y x = (x =ᴮ y) := rfl
theorem power_iff : passes δ false y x =
    (powerDomain δ y ⊓ (x =ᴮ y)) ⊔ ((powerDomain δ y)ᶜ ⊓ (x =ᴮ emptyN P)) := by
  simp only [passes,chooseM,Bool.false_eq_true,ite_false,truth_or,t_and,t_neg,truth_sub,t_eq]
  rfl

theorem whenIn (h : (powerDomain δ y).atCond p) :
    (passes δ false y x).atCond p ↔ (x =ᴮ y).atCond p := by
  rw [power_iff]
  refine ⟨fun u => ?_,fun g => left_at ⟨h,g⟩⟩
  apply Value.regular
  intro q l
  obtain ⟨s,k,b|b⟩ := chooseSide (Value.down _ l u)
  · exact ⟨s,k,b.2⟩
  exact (b.1 s le_rfl (Value.down _ (k.trans l) h)).elim

theorem whenOut (h : (powerDomain δ y)ᶜ.atCond p) :
    (passes δ false y x).atCond p ↔ (x =ᴮ emptyN P).atCond p := by
  rw [power_iff]
  refine ⟨fun u => ?_,fun g => right_at ⟨h,g⟩⟩
  apply Value.regular
  intro q l
  obtain ⟨s,k,b|b⟩ := chooseSide (Value.down _ l u)
  · exact (h s (k.trans l) b.1).elim
  exact ⟨s,k,b.2⟩

theorem fixed (u : (powerDomain δ y).atCond p) (full : Bool) :
    (passes δ full y x).atCond p ↔ (x =ᴮ y).atCond p := by
  cases full
  · exact whenIn u
  · rfl

theorem same {full : Bool} (m : (passes δ full z x).atCond p) (n : (passes δ full z y).atCond p) :
    (x =ᴮ y).atCond p := by
  cases full
  · apply Value.regular
    intro q l
    obtain ⟨s,k,h|h⟩ := Value.casesAt (powerDomain δ z) q
    · exact ⟨s,k,eq_trans ((whenIn h).mp (Value.down _ (k.trans l) m))
        (eq_flip ((whenIn h).mp (Value.down _ (k.trans l) n)))⟩
    exact ⟨s,k,eq_trans ((whenOut h).mp (Value.down _ (k.trans l) m))
      (eq_flip ((whenOut h).mp (Value.down _ (k.trans l) n)))⟩
  · exact eq_trans m (eq_flip n)

theorem changeOutput {full : Bool} (m : (passes δ full z x).atCond p) (e : (x =ᴮ y).atCond p) :
    (passes δ full z y).atCond p := by
  apply truth_subst _ m
  rintro (_|_|_|_) <;> first | exact e | exact eq_refl _ _

theorem powerChange (m : (powerDomain δ x).atCond p) (e : (x =ᴮ y).atCond p) :
    (powerDomain δ y).atCond p := by
  rw [powerDomain,bSet.subset_unfold',all_at] at m ⊢
  intro t
  exact (imp_at ..).mpr fun q l h => (imp_at ..).mp (m t) q l
    (mem_subst (eq_refl _ _) (eq_flip (Value.down _ l e)) h)

theorem emptyIn (p : P) : (powerDomain δ (emptyN P)).atCond p := by
  rw [powerDomain,bSet.subset_unfold',all_at]
  intro t
  apply (imp_at ..).mpr
  intro q _ h
  obtain ⟨_,_,u,m,_⟩ := (name_mem ..).mp h q le_rfl
  exact (ZFSet.notMem_empty u m).elim

theorem powerValid (m : (passes δ false z x).atCond p) : (powerDomain δ x).atCond p := by
  rw [power_iff] at m
  apply Value.regular
  intro q l
  obtain ⟨s,k,h|h⟩ := chooseSide (Value.down _ l m)
  · exact ⟨s,k,powerChange h.1 (eq_flip h.2)⟩
  · exact ⟨s,k,powerChange (emptyIn _) (eq_flip h.2)⟩

theorem provide (full : Bool) (n : Packed (aleph δ) z) (p : P) :
    ∃ q ≤ p, ∃ y : Candidates (aleph δ) P, (passes δ full z y.val).atCond q := by
  cases full
  · obtain ⟨q,l,h|h⟩ := Value.casesAt (powerDomain δ z) p
    · exact ⟨q,l,⟨z,n⟩,(whenIn h).mpr (eq_refl _ _)⟩
    have inf : ℵ₀ ≤ (aleph δ) := aleph0_le_aleph _
    exact ⟨q,l,⟨emptyN P,packed inf (smallEmpty inf)⟩,(whenOut h).mpr (eq_refl _ _)⟩
  · exact ⟨p,le_rfl,⟨z,n⟩,eq_refl _ _⟩

theorem domainEqH (cap : Collects (aleph δ) P) (x : Obj P) :
    hereditary (aleph (δ+1)) x = x ∈ᴮ SmallName.domain (aleph δ) P := by
  rw [← small_eq (aleph0_le_aleph _) cap,hereditary,← succ_aleph]
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun l => small_mono (Order.lt_succ_iff.mp l)
  · exact le_iSup_of_le _ (le_iSup_of_le (Order.lt_succ _) le_rfl)


end Singular.Wide.BooleanOrders
end
