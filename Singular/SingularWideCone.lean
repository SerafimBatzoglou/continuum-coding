import SingularWideRequire
noncomputable section
namespace SingularProduct.Moving.Selector
open Continuum Cardinal Set LevelTree ContinuumChoice Value
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ} {Q X : Type} [Preorder Q]
    {E : Selector κ Q X} {p q : Total S T Q X}

theorem viewCone {P : Type} [Preorder P] {U : Set (Value P)} (a b : View U) :
    (cone b).atCond a ↔ a ≤ b := by
  refine ⟨?_,fun l r h => ⟨r,le_rfl,h.trans l⟩⟩
  intro t x h g
  let v := View.read h
  change v.atCond a
  exact (le_cone.mpr (show v.atCond b from g)) _ t

variable {w : Wiring κ Q X}
theorem cone_iff (s : Sep Q) (a b : Stage S T w) :
    (cone b).atCond a ↔
      (((select w).stored S T).bit (w (.inl b.out.2.1))).atCond a ∧
      (∀ x c, b.out.2.2.val x = some c →
        (signed (((select w).stored S T).bit (w (.inr x))) c).atCond a) ∧
      ∀ n i, i ∈ (b.out.1 n).supp →
        ((select w).asks S T n i ((b.out.1 n).val i)).atCond a := by
  rw [viewCone,start s]
  constructor
  · intro l
    have d : a.out.2 ≤ b.out.2 := (extrasProjection s S T w).mono l
    refine ⟨d.1,fun x c j => (col a x c).mpr ?_,fun n i m =>
      ((select w).asks _ _ _ _ _).down l (askAt m)⟩
    exact (d.2 x (show b.out.2.2.val x ≠ none by simp [j])).trans j
  rintro ⟨l,d,h⟩
  apply enough (p := a.out) (q := b.out)
  refine ⟨⟨l,?_⟩,h⟩
  intro x m
  cases f : b.out.2.2.val x with
  | none => exact (m f).elim
  | some c => exact (col a _ _).mp (d x c f)

end SingularProduct.Moving.Selector
end
