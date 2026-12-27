import SingularPreserve
import Continuum.LocalBounds
import Continuum.ListValues
/-! Regularity bounds the relevant parts of arbitrarily large antichains
on a cone, since the whole order has size at most the successor. -/
namespace SingularProduct
open Continuum Cardinal Set
variable {P : Type} [Preorder P] {κ : Cardinal.{0}}

theorem smallCollection (inf : ℵ₀ ≤ κ) (sz : #P ≤ Order.succ κ)
    (reg : RegularIn (Order.succ κ) P) : Collects κ P := by
  intro μ le _ I sm s p
  rcases le.eq_or_lt with eq|lt
  · subst μ
    obtain ⟨e⟩ : Nonempty (P ↪ Next κ) :=
      (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
    choose a sub pair pred using fun i => antichain (s i)
    let D (i : I) (j : Next κ) (r : P) := r ∈ a i ∧ e r = j
    have one (i j k r t) (d : D i j r) (f : D i k t) (c : Compatible r t) : j = k := by
      have eq : r = t := by_contra fun ne => pair i d.1 f.1 ne c
      exact d.2.symm.trans ((congrArg e eq).trans f.2)
    obtain ⟨o⟩ := Index.nonempty (inf.trans (Order.le_succ _))
    obtain ⟨q,l,u,b⟩ := StationaryName.RegularIn.bound reg o (Order.lt_succ_iff.mpr sm) D one p
    let t (i : I) := {r ∈ a i | e r < u}
    refine ⟨q,l,t,fun i _ m => sub i m.1,?_,?_⟩
    · intro i
      let f (x : t i) : Iio u := ⟨e x.val,x.property.2⟩
      have inj : Function.Injective f := fun _ _ h =>
        Subtype.ext (e.injective (congrArg Subtype.val h))
      exact (mk_le_of_injective inj).trans (Order.lt_succ_iff.mp (Index.small u))
    · intro i r m h
      obtain ⟨v,hv,⟨w,d,g⟩⟩ := pred i r h
      exact ⟨v,⟨hv,b i (e v) v ⟨w,d.trans m,g⟩ ⟨hv,rfl⟩⟩,w,d,g⟩
  · exact ⟨p,le_rfl,s,fun _ => Subset.rfl,
      fun i => (mk_set_le _).trans (sz.trans (Order.succ_le_iff.mpr lt)),
      fun _ r _ h => ⟨r,h,r,le_rfl,le_rfl⟩⟩

open Singular (K)
theorem collectVisible {T : Trees} (h : Properties T) : Collects K (Visible T) := by
  have inf : ℵ₀ ≤ K := aleph0_le_aleph _
  apply smallCollection inf
  · rw [succ_aleph]
    exact h.2.1
  · exact h.2.2.1 _ ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ K)⟩

open SmallName Internal
open scoped Flypitch bSet
theorem exactDomain {T : Trees} [Nonempty (Visible T)] (h : Properties T)
    (x : Obj (Visible T)) (p : Visible T) :
    (x ∈ᴮ SmallName.domain K (Visible T)).atCond p ↔ HereditaryAt K x p :=
  domain_characterization (aleph0_le_aleph _) (collectVisible h) x p

theorem levelsVisible {T : Trees} [Nonempty (Visible T)] (h : Properties T) :
    FiniteLevels (Visible T) :=
  finite_uncollapsed fun κ _ => keepsCard h.2.2.1 κ
end SingularProduct
