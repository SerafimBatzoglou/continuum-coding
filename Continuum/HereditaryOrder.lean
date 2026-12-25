module

public import Continuum.PointedFormula

/-! # The good well-order on H(K⁺) with K as sole parameter -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Pointed
open Cardinal Language Template
variable {m : ℕ}
variable (F : Matrix (Params m))

def rows := composite F (formula m)

theorem hereditary_order (h : (sentence F).holds (mem (m := m))) :
    ∃ e : Enumeration F,
      IsWellOrder (V m) (listing e).before ∧
      Nonempty ((listing e).before ≃r (LT.lt : Index m → _ → _)) ∧
      (∀ A : ZFSet.{0}, (Prefix.formula (rows F)).inV (Ideal.inputs (r m) A) ↔
        ∃ y : V m, ∀ z : ZFSet.{0}, z ∈ A ↔
          ∃ x : V m, (listing e).before x y ∧ x.val = z) ∧
      (∀ x y : V m,
        ((Catalog.positive true (rows F)).inClass (entry (top m) x y) ↔
          (listing e).before x y) ∧
        ((Catalog.negative true (rows F)).inClass (entry (top m) x y) ↔
          ¬ (listing e).before x y)) := by
  obtain ⟨e⟩ := ((enumeration_iff F).mp h).2
  let D := catalog e _ (accurate m)
  refine ⟨e,D.wellOrder,D.orderType,D.good,?_⟩
  intro x y
  have g := D.delta true (fun u v =>
    ⟨fun _ => ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩,fun _ => trivial⟩) x y
  have eq : D.Compares x y ↔ (listing e).before x y := by
    refine ⟨?_,fun h => ⟨x,y,rfl,rfl,h⟩⟩
    rintro ⟨u,v,eu,ev,p⟩
    change u = x at eu
    change v = y at ev
    subst u v
    exact p
  rw [eq] at g
  exact g

end Continuum.FiniteHeight.Pointed
end
