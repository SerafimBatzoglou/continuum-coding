import Continuum.LiteralThreshold

/-! # The common strictly positive threshold before any coloring (unified §6) -/

noncomputable section
namespace Continuum.BooleanTest
open Cardinal Value Ordinal
variable {I V X Y : Type} {z : V → Mu → Mu} {tag : V → Mu}

/-- The embedding selects the surviving indices. The chart contains the
countable disjoint lists, and no presentation of a name is an input. -/
theorem literal_bound (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (big : ℵ₁ < #I) (inj : Function.Injective z)
    (x : I → Real (Level (Labels.label tag z) X Y)) :
    ∃ (J : Type) (f : J ↪ I) (c : Chart J V) (δ : Mu), ℵ₁ < #J ∧
      0 < indexOrd δ ∧ (∀ i j l, tag (c.list i l) = tag (c.list j l)) ∧
      ∀ a : Fin 3 ↪ J, c.Good tag z a →
        below (columns (x (f (a 0))) (x (f (a 1))) (x (f (a 2)))) δ = ⊤ := by
  choose n small read _ using fun i => (pack (x i)).nice Level.ccc (pack_regular _)
  obtain ⟨J,f,c,δ,k,pos,tags,bound⟩ := Numbering.delta ch big tag z inj n small
  have l : 0 < indexOrd δ := lt_of_le_of_lt (bot_le : 0 ≤ indexOrd Labels.zero)
    ((typein_lt_typein (LT.lt : Mu → Mu → Prop)).mpr pos)
  refine ⟨J,f,c,δ,k,l,tags,?_⟩
  intro a g
  rw [below_eq]
  refine top_unique fun p _ => ⟨l,bound_forces_low (x := x ∘ f)
    (a := a 0) (b := a 1) (c := a 2) ?_ p⟩
  intro q ν e
  apply bound a g ν
  unfold Numbering.HasValue
  simp only [Function.comp_apply,read]
  exact ⟨q,⟨e⟩⟩

end Continuum.BooleanTest
end
