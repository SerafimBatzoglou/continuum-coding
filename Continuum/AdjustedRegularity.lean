import Continuum.WidthCollection
import Continuum.RelativeClubs

/-! # Closure points and regularity in the current-power iteration -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}


open StationaryName

theorem project_points (π : Projection X P) (onto : Function.Surjective π.proj)
    (cl : ClosurePoints ρ X) : ClosurePoints ρ P := by
  intro U sz F single p b
  obtain ⟨x,rfl⟩ := onto p
  let G (u i j) (z : X) := ∃ t, π.proj z ≤ t ∧ F u i j t
  have fn : ∀ u i j k z w, G u i j z → G u i k w → Compatible z w → j = k := by
    rintro u i j k z w ⟨t,d,m⟩ ⟨r,l,n⟩ ⟨v,h,e⟩
    exact single _ _ _ _ _ _ m n ⟨π.proj v,(π.mono h).trans d,(π.mono e).trans l⟩
  obtain ⟨y,k,a,h,g⟩ := cl U sz G fn x b
  refine ⟨π.proj y,π.mono k,a,h,?_⟩
  intro u i l j r d m
  obtain ⟨v,t,e⟩ := π.lift y r d
  exact g u i l j v t ⟨r,e,m⟩

theorem product_points (inf : ℵ₀ ≤ μ) (sz : #X ≤ μ) (cl : ShortClosed (Order.succ μ) Y)
    (e : P ≃o X × Y) : ClosurePoints (Order.succ μ) P := by
  have kn : PairKnaster (Order.succ μ) X := by
    intro J f big
    have lt : μ < #(Set.univ : Set J) := by
      rw [mk_univ]
      exact Order.succ_le_iff.mp big
    obtain ⟨s,_,h,eq⟩ := Delta.thin inf _ lt f sz
    exact ⟨s,Order.succ_le_iff.mpr h,fun i hi j hj =>
      ⟨f i,le_rfl,(eq i hi j hj).le⟩⟩
  have reg : RegularHeight (Order.succ μ) := ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  let f : Y × X ≃o P := OrderIso.prodComm.trans e.symm
  let π : Projection (Y × X) P := ⟨f,f.monotone,fun p s l =>
    ⟨f.symm s,(f.symm_apply_le).mpr l,(f.apply_symm_apply s).le⟩⟩
  exact project_points π f.surjective
    (closure_points reg _ cl (Projection.OverKnaster.quotient (Projection.left_knaster Y kn) reg cl))

theorem Iterated.points (it : Iterated n P) (j : ℕ) : ClosurePoints (height (j+1)) P := by
  obtain ⟨π,onto⟩ := it.presentation
  exact project_points π onto (product_points (infinite _) (small_first n j)
    (tail_closed n j) (cut n j))

theorem Iterated.regular (it : Iterated n P) (j : ℕ) : RegularIn (height (j+1)) P :=
  regular_in (height_reg j) (it.points j)

end Continuum.Preparation.Batch
end
