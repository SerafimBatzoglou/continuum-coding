import Continuum.RaisedConsequences

/-! # The power-set assertion of §11 without a specified well-order or formula -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Relative
open Cardinal Language SmallName SmallName.Internal Value bSet Fol
open Preparation StationaryName Large
open Values (Jech32 Jech615)
open Template Raised Raised.ListAt

variable {P : Type} [Preorder P] [Nonempty P] {m n : ℕ}

def predecessor (E x y : Obj P) := bSet.pair x y ∈ᴮ E

/-- No order type, comparison formulas or decoder appear in the definition.
The last equation evaluates the segment formula on all names in V. -/
structure PowerOrder (K E : Obj P) (φ : Existential Bool) : Prop where
  domain : ∀ x y, predecessor E x y ≤ (x ⊆ᴮ K ⊓ y ⊆ᴮ K)
  strict : ∀ x y, predecessor E x y ≤ (x =ᴮ y)ᶜ
  trans : ∀ x y z, predecessor E x y ⊓ predecessor E y z ≤ predecessor E x z
  linear : ∀ x y, x ⊆ᴮ K ⊓ y ⊆ᴮ K ≤ predecessor E x y ⊔ (x =ᴮ y ⊔ predecessor E y x)
  least : ∀ S : Obj P, (⨆ x, x ⊆ᴮ K ⊓ x ∈ᴮ S) ≤
    ⨆ x, x ⊆ᴮ K ⊓ (x ∈ᴮ S ⊓ (⨆ y, y ∈ᴮ S ⊓ predecessor E y x)ᶜ)
  good : ∀ A : Obj P, existsIn (Ideal.inputs K A) φ (fun _ => ⊤) =
    ⨆ y, y ⊆ᴮ K ⊓ ⨅ x, (x ∈ᴮ A ⟹ predecessor E x y) ⊓ (predecessor E x y ⟹ x ∈ᴮ A)

variable {G : NodeAt (m+1) → Obj P → Value P} {φ : Existential FiniteHeight.Entry}

/-- Assemble one graph on all cones, using the full power set as the support. -/
theorem global_graph (a : ∀ p, GoodAt p (powerDomain m) G false φ) :
    ∃ E : Obj P, predecessor E = earlier G := by
  let X := bv_powerset (topSet P m)
  refine ⟨binary X X (earlier G),?_⟩
  funext x y
  apply Value.ext
  intro p
  obtain ⟨R,e⟩ := (a p).graph
  refine binary_mem ?_ ?_
  · intro u v x y q l b c h
    exact (e x y q l).mp (mem_subst (pair_of_eq b c) (eq_refl _ _) ((e u v q l).mpr h))
  · intro u v q l h
    have d := (a p).domain u v q l h
    exact ⟨le_cone.mp (mem_powerset_iff.mpr (le_cone.mpr d.1)),
      le_cone.mp (mem_powerset_iff.mpr (le_cone.mpr d.2))⟩

theorem power_order (a : ∀ p, GoodAt p (powerDomain m) G false φ) :
    ∃ E : Obj P, PowerOrder (topSet P m) E (Prefix.formula φ) := by
  obtain ⟨E,e⟩ := global_graph a
  refine ⟨E,?_⟩
  constructor <;> rw [e]
  · exact fun x y p => (a p).domain x y p le_rfl
  · exact fun x y p => (a p).strict x y p le_rfl
  · exact fun x y z p h => (a p).trans x y z p le_rfl h.1 h.2
  · exact fun x y p => (a p).linear x y p le_rfl
  · exact fun S p => (a p).least (fun x => x ∈ᴮ S) p le_rfl
  · exact fun A => Value.ext fun p => (a p).good A p le_rfl

end Continuum.FiniteHeight.Relative
end
