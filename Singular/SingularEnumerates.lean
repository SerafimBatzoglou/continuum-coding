import SingularConclusion
import Continuum.InternalPlateau
/-! Direct upper and lower bounds for Boolean power sets. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Powers
open Continuum SmallName Internal Value Cardinal Ordinal Preparation SingularProduct
variable {P : Type} [Preorder P] {κ μ : Cardinal.{0}} {T : Trees}

theorem shrinkNames (inf : ℵ₀ ≤ κ) (c : CollectsAt κ P)
    (sz : #P ≤ μ) (le : κ ≤ μ) (pow : μ ^ κ = μ) : Enumerates P κ μ := by
  let S := {s : Set P // #s ≤ κ}
  have n : #S ≤ μ := Preparation.bounded (inf.trans le) pow sz
  have small : #(Continuum.Index κ → S) ≤ μ := by
    rw [mk_arrow,mk_ord_toType,Cardinal.lift_id,Cardinal.lift_id]
    exact (power_le_power_right n).trans_eq pow
  let F (t : Continuum.Index κ → S) (i : Continuum.Index κ) :=
    Value.close (fun q => ∃ z ∈ (t i).val, q ≤ z)
  apply Enumerates.of_small small F
  intro X p
  obtain ⟨q,l,t,m,b,d⟩ := c _ (mk_ord_toType κ).le (fun i => {u | (X i).atCond u}) p
  refine ⟨q,l,fun i => ⟨t i,b i⟩,fun i r k => ?_⟩
  constructor
  · intro u
    apply (X i).regular
    intro s a
    obtain ⟨v,e,z,h,g⟩ := u s a
    exact ⟨v,e,(X i).down g (m _ h)⟩
  · intro u s a
    obtain ⟨z,h,v,e,g⟩ := d i s (a.trans k) ((X i).down a u)
    exact ⟨v,e,z,h,g⟩

theorem enumerate (h : Properties T) (gch : 2 ^ K = Order.succ K) :
    Enumerates (Visible T) K (Order.succ K) := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  refine shrinkNames inf ((collectVisible h).here inf) (by rw [succ_aleph]; exact h.2.1)
    (Order.le_succ _) ?_
  rw [← gch,← power_mul,mul_eq_self inf]

theorem many : Nonempty (Continuum.Index (Order.succ K) ↪ (ℕ → Bits)) := by
  apply (Cardinal.le_def _ _).mp
  rw [mk_arrow,mk_ord_toType,Cardinal.mk_nat,mk_ord_toType,Cardinal.lift_id,Cardinal.lift_id]
  apply Order.succ_le_iff.mpr
  have h := lt_power_cof_ord (show ℵ₀ ≤ K from aleph0_le_aleph _)
  rwa [show K.ord = ω_ ω from ord_aleph _,cof_omega isSuccLimit_omega0,cof_omega0] at h

theorem reals (h : Properties T) :
    ∃ F : Continuum.Index (Order.succ K) → ℕ → Value (Visible T),
      ∀ i j, i ≠ j → ∀ p : Visible T, ∃ q ≤ p,
        ∃ n, (F i n).atCond q ∧ ((F j n)ᶜ).atCond q := by
  obtain ⟨e,sep⟩ := h.2.2.2.2.1
  obtain ⟨f⟩ := many
  let a : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let F (i : Continuum.Index (Order.succ K)) (n : ℕ) :=
    Write.side (Write.table T) (e (f i (a.symm n).1,(a.symm n).2)) true
  refine ⟨F,fun i j ne p => ?_⟩
  obtain ⟨m,t⟩ := Function.ne_iff.mp (f.injective.ne ne)
  obtain ⟨q,l,n,u,v⟩ := sep _ _ t p
  refine ⟨q,l,a (m,n),?_⟩
  simp only [F,Equiv.symm_apply_apply]
  refine ⟨(Write.sideAtTable _ _).mpr u,fun r k y => ?_⟩
  have s := (Write.sideAtTable _ _).mp y
  have b := h.2.2.2.1 _ _ q r k v
  exact Bool.false_ne_true (Option.some.inj (b.symm.trans s))

theorem powerValues [Nonempty (Visible T)] (h : Properties T)
    (gch : 2 ^ K = Order.succ K) (ν : Cardinal.{0}) (lo : ℵ₀ ≤ ν) (hi : ν ≤ K) :
    let A := bSet.bv_powerset (ground (Visible T) ν.ord)
    let B := ground (Visible T) (Order.succ K).ord
    Internal.compare A B = ⊤ ∧ Internal.compare B A = ⊤ := by
  obtain ⟨f,d⟩ := reals h
  exact ⟨compare_upper ((enumerate h gch).smaller hi),lower_of_reals lo f d⟩

end Singular.Powers
end
