import SingularGenericGrounds

noncomputable section
namespace Singular.Obstructions
open Continuum Language Godel Cardinal Inner Ordinal Wide
variable {κ δ : Cardinal.{0}}

theorem wideCover (j : ModelTheorem) {inf : ℵ₀ ≤ κ} (h : Param.Holds inf) :
    ∃ A : Z, A ⊆ κ.ord.toZFSet ∧ ∀ x : Z, Height.At (Order.succ κ) x → ClassOf A x := by
  obtain ⟨A,r⟩ := Param.obtains h
  refine ⟨A,r.valid.1.1,?_⟩
  intro x m
  obtain ⟨c,_,g,t⟩ := r.covers x m
  have q := j A (criteria _)
  rw [← t]
  exact innerValue q (hasPredicate _) (q.base _ g)

theorem noParameter (j : ModelTheorem) (r : Martin) (inf : ℵ₀ ≤ κ)
    (h : Measurable δ) (l : κ < δ) : ¬ Param.Holds inf := by
  intro t
  obtain ⟨A,a,g⟩ := wideCover j t
  obtain ⟨u,m,n⟩ := omission j r inf h l a
  exact n (g u (Param.subset inf m (Param.point inf).property))

theorem noFirst (j : ModelTheorem) (r : Martin) (s : κ.IsSingular) (big : ℵ₀ < κ)
    (h : Measurable δ) (l : κ < δ) : ¬ First.Holds κ :=
  fun t => noParameter j r big.le h l (First.specializes s big t)

theorem blocked (j : ModelTheorem) (r : Martin) (m : Unbounded) :
    ¬ First.Holds K ∧ ∀ κ : Cardinal.{0}, ∀ inf : ℵ₀ ≤ κ, ¬ Param.Holds inf := by
  have b (κ) (inf : ℵ₀ ≤ κ) : ¬ Param.Holds inf := by
    obtain ⟨δ,l,h⟩ := m κ
    exact noParameter j r inf h l
  have big := First.fixedCof.symm.trans_lt isSingular_aleph_omega0.cof_ord_lt
  exact ⟨fun t => b _ big.le (First.specializes isSingular_aleph_omega0 big t),b⟩

end Singular.Obstructions
end
