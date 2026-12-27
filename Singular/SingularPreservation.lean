import SingularDecision
/-! Regularity descends to the forcing for the coded intermediate model,
    including its Cohen part. -/
namespace SingularProduct
open Continuum Set Cardinal
variable {P C : Type} [Preorder P] [Preorder C] {κ K : Cardinal.{0}}
    {F : ℕ → Type} [∀ n, Preorder (F n)] {μ : ℕ → Cardinal.{0}}

theorem regularDown (π : Projection P C) (onto : Function.Surjective π.proj)
    (h : RegularIn κ P) : RegularIn κ C := by
  intro α l q f total single co
  obtain ⟨p,rfl⟩ := onto q
  let g i j := BooleanTest.pull π (f i j)
  apply h α l p g
  · intro i
    rw [show (⨆ j, g i j) = BooleanTest.pull π (⨆ j, f i j) from
      (BooleanTest.pull_join _ _).symm]
    exact total i
  · exact fun x k i a b => single _ (π.mono k) i a b
  · intro j
    have t : (BooleanTest.pull π (⨆ i, ⨆ k : Ici j, f i k.val)).atCond p := co j
    simp only [BooleanTest.pull_join] at t
    exact t

theorem withSmall (h : Ladder K μ F) (sz : #C ≤ K) :
    RegularIn (Order.succ K) (Full F × C) := by
  intro α lt p f _ single co
  let J := α.ToType × ↥(Iic p.2)
  have inf := (h.inf 0).trans (h.small 0).le
  have small : #J ≤ K := by
    have a : #α.ToType ≤ K :=
      (mk_toType α).le.trans (Order.lt_succ_iff.mp (lt_ord.mp lt))
    have b : #↥(Iic p.2) ≤ K :=
      (mk_le_of_injective (Subtype.val_injective (p := fun c => c ∈ Iic p.2))).trans sz
    simp only [J,mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' a b).trans_eq (mul_eq_self inf)
  let g (i : J) (a : Next K) := Value.close (fun r => (f i.1 a).atCond (r,i.2.val))
  have one (q : Full F) (l : q ≤ p.1) (i : J) (a b : Next K)
      (s : (g i a).atCond q) (t : (g i b).atCond q) : a = b := by
    obtain ⟨r,k,d⟩ := s q le_rfl
    obtain ⟨u,v,e⟩ := t r k
    exact single (u,i.2.val) ⟨v.trans (k.trans l),i.2.property⟩ _ _ _
      ((f _ _).down (show (u,i.2.val) ≤ (r,i.2.val) from ⟨v,le_rfl⟩) d) e
  obtain ⟨q,k,z,e⟩ := bounded h small p.1 g one
  obtain ⟨r,l,i,d⟩ := (Value.some_at ..).mp (co z) (q,p.2) ⟨k,le_rfl⟩
  obtain ⟨s,m,j,u⟩ := (Value.some_at ..).mp d r le_rfl
  apply (show z ≤ j.val from j.property).not_gt
  refine e s.1 (m.1.trans l.1) (i,⟨s.2,m.2.trans l.2⟩) j.val ?_
  intro t v
  exact ⟨t,le_rfl,(f i j.val).down (show (t,s.2) ≤ s from ⟨v,le_rfl⟩) u⟩

theorem cohenSmall : #(Cohen Bits Bool) ≤ Singular.K := by
  classical
  have inf : ℵ₀ ≤ Singular.K := aleph0_le_aleph _
  refine (mk_le_of_injective Cohen.describe_injective).trans ?_
  refine (mk_le_of_surjective List.toFinset_surjective).trans ?_
  apply (mk_list_le_max _).trans
  apply max_le inf
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' (mk_ord_toType _).le (mk_le_aleph0.trans inf)).trans_eq (mul_eq_self inf)

theorem visibleRegular {T : Trees} (h : Arithmetic) (g : Forest T) :
    RegularIn (ℵ_ (Ordinal.omega0+1)) (Visible T) := by
  rw [← succ_aleph]
  apply regularDown (showPart T) (ontoPart T)
  exact withSmall (actualLadder T _ h g) cohenSmall

end SingularProduct
