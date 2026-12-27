import SingularCellAgreement
/-! A small presentation of the hull and its exact inverse-image algebra. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Set ContinuumChoice BooleanTest
variable {P : Type} [Preorder P]

structure View (U : Set (Value P)) where
  out : P

namespace View
variable {U : Set (Value P)}
instance : Preorder (View U) where
  le p q := ∀ x ∈ hull U, x.atCond q.out → x.atCond p.out
  le_refl _ _ _ t := t
  le_trans _ _ _ a b x h t := a x h (b x h t)

theorem size (U : Set (Value P)) : #(View U) ≤ #P :=
  mk_le_of_injective (f := out) fun _ _ e => congrArg mk e

theorem coverAt (q : View U) (p : P) :
    (cover (hull U) (Value.cone q.out)).atCond p ↔ (⟨p⟩ : View U) ≤ q := by
  change (∀ x ∈ {x ∈ hull U | Value.cone q.out ≤ x}, x.atCond p) ↔ _
  exact ⟨fun h x m d => h x ⟨m,Value.le_cone.mpr d⟩,
    fun h x m => h x m.1 (Value.le_cone.mp m.2)⟩

def project (U : Set (Value P)) : Projection P (View U) where
  proj := View.mk
  mono := fun _ _ l x _ t => x.down l t
  lift p q l := by
    by_contra! h
    have d : (cover (hull U) (Value.cone q.out))ᶜ.atCond p := by
      intro r k a
      exact h r k ((coverAt q _).mp a)
    have c := hull_closed U
    have no := l _ (c.compl (c.cover_mem _)) d
    exact no q.out le_rfl ((coverAt q _).mpr le_rfl)

theorem onto (U : Set (Value P)) : Function.Surjective (project U).proj :=
  fun p => ⟨p.out,rfl⟩

def read {x : Value P} (g : x ∈ hull U) : Value (View U) where
  atCond q := x.atCond q.out
  down l t := l x g t
  regular := by
    intro p h
    apply x.regular
    intro q l
    obtain ⟨s,k,t⟩ := h _ ((project U).mono l)
    obtain ⟨r,u,d⟩ := (project U).lift _ s k
    exact ⟨r,u,d x g t⟩

theorem inside (v : Value (View U)) : pull (project U) v ∈ hull U := by
  let f := fun q : View U => cover (hull U) (Value.cone q.out)
  let R := f '' {q | v.atCond q}
  have eq : pull (project U) v = sSup R := by
    apply le_antisymm
    · intro p h
      exact le_sSup (s := R) (mem_image_of_mem f h) p ((coverAt _ _).mpr le_rfl)
    · apply sSup_le
      rintro _ ⟨q,hq,rfl⟩ p hp
      exact v.down ((coverAt q p).mp hp) hq
  rw [eq]
  apply (hull_closed _).join
  rintro _ ⟨q,_,rfl⟩
  exact (hull_closed _).cover_mem _

theorem exactImage (U : Set (Value P)) :
    range (pull (project U)) = hull U := by
  ext x
  exact ⟨fun ⟨_,e⟩ => e ▸ inside _,fun h => ⟨read h,Value.ext fun _ => Iff.rfl⟩⟩
end View

end SingularProduct.Moving
end
