import Continuum.ClosedPoints
import Continuum.LocalCollection

/-! # Simultaneous local collection through a projected product -/

namespace Continuum.Preparation.Batch
open Cardinal
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y] {μ : Cardinal.{0}}

theorem collect_product (reg : RegularHeight (Order.succ μ)) (cl : ShortClosed (Order.succ μ) Y)
    (sx : #X ≤ μ) (f : X × Y ≃o P) [Preorder I] (π : Projection P I)
    (onto : Function.Surjective π.proj) : CollectsAt μ I := by
  classical
  intro J size S p
  obtain ⟨a,rfl⟩ := onto p
  obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective a
  let g (u : X) (z : Y) := π.proj (f (u,z))
  let d (j : J × X) (z : Y) := ∀ t ≤ z, ∀ r ∈ S j.1, g j.2 t ≤ r →
    ∃ w ∈ S j.1, g j.2 z ≤ w
  have many (j z) (_ : z ≤ y) : ∃ t ≤ z, d j t := by
    by_cases e : ∃ t ≤ z, ∃ r ∈ S j.1, g j.2 t ≤ r
    · obtain ⟨t,l,r,m,k⟩ := e
      exact ⟨t,l,fun _ _ _ _ _ => ⟨r,m,k⟩⟩
    · exact ⟨z,le_rfl,fun t l r m k => (e ⟨t,l,r,m,k⟩).elim⟩
  have down (j z t) (l : t ≤ z) (e : d j z) : d j t := by
    intro v k r m a
    obtain ⟨w,b,c⟩ := e v (k.trans l) r m a
    exact ⟨w,b,(π.mono (f.monotone (show (j.2,t) ≤ (j.2,z) from ⟨le_rfl,l⟩))).trans c⟩
  have sz : #(J × X) < Order.succ μ := by
    rw [mk_prod,lift_id,lift_id]
    exact mul_lt_of_lt reg.unct.le (Order.lt_succ_iff.mpr size) (Order.lt_succ_iff.mpr sx)
  obtain ⟨z,l,b⟩ := together reg cl sz y d many down
  let D (j : J) := {u : X | ∃ w ∈ S j, g u z ≤ w}
  choose w mem le using fun j (u : D j) => u.property
  refine ⟨g x z,π.mono (f.monotone ⟨le_rfl,l⟩),fun j => Set.range (w j),?_,?_,?_⟩
  · rintro j _ ⟨u,rfl⟩
    exact mem j u
  · exact fun j => mk_range_le.trans ((mk_subtype_le _).trans sx)
  · intro j r k m
    obtain ⟨a,h,e⟩ := π.lift (f (x,z)) r k
    obtain ⟨⟨u,t⟩,rfl⟩ := f.surjective a
    have tz := (f.le_iff_le.mp h).2
    let v : D j := ⟨u,b (j,u) t tz r m e⟩
    exact ⟨_,Set.mem_range_self v,g u t,e,(π.mono (f.monotone
      (show (u,t) ≤ (u,z) from ⟨le_rfl,tz⟩))).trans (le j v)⟩

end Continuum.Preparation.Batch
