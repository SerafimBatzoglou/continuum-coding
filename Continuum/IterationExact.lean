module

public import Continuum.TreeLevels
public import Continuum.ExactReadings

/-! # The two independent uses of the level projection for the combined order -/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Cardinal Exclusion BooleanTest

variable {B : Set Mu} {X I : Type} [LinearOrder I] [WellFoundedLT I]

abbrev tag (B : Set Mu) (a : B × Kappa) := a.1.val

abbrev Base (z : B × Kappa → Mu → Mu) (X : Type) :=
  Q (Labels.label (tag B) z) × Cohen X Bool

variable {z : B × Kappa → Mu → Mu} {T : Trees (Base z X) I}

/-- No assumption of thinning on the iteration or of pre-existing
level maps. For each omitted tag the bound precedes every coloring. -/
theorem Plan.block (D : Plan T) (ccc : CCC D.Cond)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (inj : Function.Injective z)
    {i : Mu} (groups : Supplies i (tag B) z) (x : Kappa → Real D.Cond) :
    Blocked i x :=
  two_levels D.levels ccc groups ch inj x

theorem Plan.exact_tags (D : Plan T) (ccc : CCC D.Cond)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (inj : Function.Injective z)
    (missing : ∀ i ∉ B, Supplies i (tag B) z) :
    {i | ∃ x : Kappa → Real D.Cond, Witness i x} = B := by
  apply exact_two D.levels ccc B ch inj (Labels.prefix_colors z ch) _ missing
  intro i hi
  exact ⟨⟨fun a => (⟨i,hi⟩,a),fun _ _ h => congrArg Prod.snd h⟩,fun _ => rfl⟩

end Continuum.Iteration
end
