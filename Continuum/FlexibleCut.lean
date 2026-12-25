import Continuum.ClosedTransfer

/-! # Internal satisfaction with different ground and internal cardinal bounds -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName.Internal
open Cardinal Language Value bSet Fol
variable {P : Type} [Preorder P] [Nonempty P] {n : ℕ} {κ : Cardinal.{0}}


/-- The ordinal describing the predecessor and the bound on the
ground names used for H can differ after a collapse. -/
theorem domain_by (a d : Obj P) (size : ∀ x, small x a = x ∈ᴮ d) (y : Obj P) :
    evalF (P := P) (DVec.cons y (DVec.cons a DVec.nil)) (isDomain 0 1) = y =ᴮ d := by
  rw [evalF,isDomain,boolean_realize_bounded_formula_and,eq_iff_subset_subset,
    subset_unfold',subset_unfold']
  congr 1 <;> rw [boolean_realize_bounded_formula] <;> apply iInf_congr <;> intro x <;>
    rw [boolean_realize_bounded_formula,predicate_eq]
  · change (x ∈ᴮ y ⟹ small x a) = _
    erw [size x]
  · change (small x a ⟹ x ∈ᴮ y) = _
    erw [size x]

theorem overH_by {U E : Type} [Fintype U] [Fintype E] (a d : Obj P)
    (id : ∀ y, evalF (P := P) (DVec.cons y DVec.nil) (level n 0) = y =ᴮ a)
    (size : ∀ x, small x a = x ∈ᴮ d) (φ : PiTwo U E) :
    boolean_realize_sentence (_root_.V (Value P)) (overH n φ) =
      truth φ.relative (fun _ => d) := by
  unfold overH
  change evalF (P := P) DVec.nil _ = _
  rw [select _ a _ _ id,claim]
  erw [select _ d _ _ (domain_by a d size)]
  exact Translate.encode_eq _ _ _

end Continuum.SmallName.Internal
end
