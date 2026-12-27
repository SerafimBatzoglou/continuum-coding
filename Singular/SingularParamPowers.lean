import SingularParamGood
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Param
open Continuum SmallName Internal Language Value Cardinal Godel
open Language.Matrix (block)
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
    {U E : Type} [Fintype U] [Fintype E]

open SingularProduct.Moving (Scale Table Result Columns Stage Wiring select Sep)
open Preparation
variable {S : Scale κ} {T : SingularProduct.Moving.Table κ} {R : Type}
    [Preorder R] {w : Wiring κ R (Columns κ)}

theorem many (inf : ℵ₀ ≤ κ) (c : κ.ord.cof = ℵ₀) :
    Nonempty (Continuum.Index (Order.succ κ) ↪ (ℕ → Continuum.Index κ)) := by
  apply (Cardinal.le_def _ _).mp
  rw [mk_arrow,mk_ord_toType,Cardinal.mk_nat,mk_ord_toType,Cardinal.lift_id,Cardinal.lift_id]
  exact Order.succ_le_iff.mpr (by simpa only [c] using lt_power_cof_ord inf)

theorem reals (r : Result S T w) (c : κ.ord.cof = ℵ₀) :
    ∃ F : Continuum.Index (Order.succ κ) → ℕ → Value (Stage S T w),
      ∀ i j, i ≠ j → ∀ p : Stage S T w, ∃ q ≤ p,
        ∃ n, (F i n).atCond q ∧ ((F j n)ᶜ).atCond q := by
  obtain ⟨f⟩ := many S.infκ c
  let a : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let F (i : Continuum.Index (Order.succ κ)) (n : ℕ) :=
    ((select w).stored S T).bit (w (.inr (f i (a.symm n).1,(a.symm n).2)))
  refine ⟨F,fun i j ne p => ?_⟩
  obtain ⟨m,t⟩ := Function.ne_iff.mp (f.injective.ne ne)
  obtain ⟨q,l,n,u,v⟩ := r.columns p _ _ t
  refine ⟨q,l,a (m,n),?_⟩
  simp only [F,Equiv.symm_apply_apply]
  exact ⟨u,v⟩

def Plateau (κ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] :=
  ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ κ →
    let A := bSet.bv_powerset (ground P ν.ord)
    let B := ground P (Order.succ κ).ord
    Internal.compare A B = ⊤ ∧ Internal.compare B A = ⊤

theorem powerValues [Nonempty (Stage S T w)] (L : Singular.LocalGround κ)
    (r : Result S T w) (sm : #R ≤ S.width 0) (c : κ.ord.cof = ℵ₀) :
    Plateau κ (Stage S T w) := by
  have gch := powerGCH S.infκ (L.power S.infκ le_rfl)
  have e : Enumerates (Stage S T w) κ (Order.succ κ) := by
    refine Powers.shrinkNames S.infκ ((Fresh.capacity r sm).here S.infκ) r.size (Order.le_succ _) ?_
    rw [← gch,← power_mul,mul_eq_self S.infκ]
  obtain ⟨f,d⟩ := reals r c
  intro ν lo hi
  exact ⟨compare_upper (e.smaller hi),lower_of_reals lo f d⟩

def Conclusions (inf : ℵ₀ ≤ κ) := Holds inf →
  (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ κ → 2 ^ ν = Order.succ κ) ∧ Ordering.Both inf

theorem conclusions (inf : ℵ₀ ≤ κ) : Conclusions inf :=
  fun h => ⟨plateau h,Ordering.bothOrders h⟩

end Singular.Wide.Param
end
