import SingularFinite
namespace SingularProduct
open Continuum Cardinal Ordinal Set
open Continuum.FiniteHeight (base)
open Singular (K)
variable {T : Trees}

theorem visibleSize (h : Arithmetic) (g : Forest T) (atK : 2^K = Order.succ K) :
    #(Visible T) ≤ Order.succ K := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  have kSucc := (Order.le_succ K)
  have prod : #(Full (Rows T)) ≤ Order.succ K := by
    rw [mk_pi]
    apply (prod_le_prod _ (fun _ => 2^K) (fun n => ?_)).trans
    · rw [prod_const',mk_nat,← Cardinal.power_mul,mul_eq_left inf inf aleph0_pos.ne',atK]
    · rw [atK]
      exact (localSize (widthInf n).le (h (2*n+1)) (g.size n)).trans
        ((aleph_le_aleph.mpr (natCast_lt_omega0 _).le).trans kSucc)
  have inj : Function.Injective (Visible.out (T := T)) := by rintro ⟨x⟩ ⟨y⟩ e; exact congrArg Visible.mk e
  apply (mk_le_of_injective inj).trans
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' prod (cohenSmall.trans kSucc)).trans_eq (mul_eq_self (inf.trans kSucc))

theorem larger {P : Type} [Preorder P] {ρ : Cardinal.{0}}
    (reg : RegularHeight ρ) (size : #P < ρ) : RegularIn ρ P := by
  intro α l p f _ single co
  let I := α.ToType × ↥(Iic p)
  have small : #I < ρ := by
    have a := (mk_toType α).trans_lt (lt_ord.mp l)
    have b : #↥(Iic p) < ρ :=
      (mk_le_of_injective (Subtype.val_injective (p := fun q => q ∈ Iic p))).trans_lt size
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact mul_lt_of_lt reg.unct.le a b
  obtain ⟨zero⟩ := Index.nonempty reg.unct.le
  have ex (i : I) : ∃ a, ∀ b, (f i.1 b).atCond i.2.val → b = a := by
    by_cases d : ∃ b, (f i.1 b).atCond i.2.val
    · obtain ⟨b,t⟩ := d
      exact ⟨b,fun c r => single _ i.2.property _ c b r t⟩
    · exact ⟨zero,fun b r => (d ⟨b,r⟩).elim⟩
  choose a ha using ex
  obtain ⟨z,k⟩ := strictBound reg small a
  obtain ⟨q,m,i,d⟩ := (Value.some_at ..).mp (co z) p le_rfl
  obtain ⟨s,v,b,t⟩ := (Value.some_at ..).mp d q le_rfl
  exact b.property.not_gt ((ha (i,⟨s,v.trans m⟩) _ t).trans_lt (k _))

theorem allRegular (h : Arithmetic) (g : Forest T) (atK : 2^K = Order.succ K)
    {ρ : Cardinal.{0}} (reg : RegularHeight ρ) : RegularIn ρ (Visible T) := by
  rcases lt_trichotomy (Order.succ K) ρ with l | e | s
  · exact larger reg ((visibleSize h g atK).trans_lt l)
  · subst ρ
    rw [succ_aleph]
    exact visibleRegular h g
  have lt : ρ < K := by
    apply lt_of_le_of_ne (Order.lt_succ_iff.mp s)
    intro eq
    have cf := reg.cof_eq
    unfold Index at cf
    rw [cof_toType,eq,ord_aleph,cof_omega isSuccLimit_omega0,cof_omega0] at cf
    exact reg.unct.ne (cf.trans eq.symm)
  obtain ⟨m,l⟩ := cofinal ρ lt
  have reduce (i : ℕ) (s : ρ ≤ base i) : RegularIn ρ (Visible T) := by
    induction i with
    | zero => rw [FiniteHeight.base0] at s; exact (reg.unct.not_ge s).elim
    | succ i ih =>
      rcases s.eq_or_lt with eq | l
      · rw [eq]; exact finiteRegular h g i
      · rw [← FiniteHeight.succ] at l
        exact ih (Order.lt_succ_iff.mp l)
  exact reduce _ l.le
end SingularProduct
