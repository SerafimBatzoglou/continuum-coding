import Continuum.OrderGraphs

/-! # The good well-order criterion in a Boolean extension -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q r : P} {m : ℕ}
    {D : Obj P → Value P} {G : Index m → Obj P → Value P}
    {x y z : Obj P} {i j : Index m}

open Language.Matrix (add)
open Iteration.Final Tower.Full
variable {F : Language.Matrix (Params m)}

variable {φ : Existential FiniteHeight.Entry} {bag b : Obj P}

open ListAt
variable {A : Obj P}
variable {H : Obj P → Value P}

/-- All comparisons are on arbitrary names. Both the relation and the
isomorphism with the indicated initial ordinal have set representatives. -/
structure GoodAt (p : P) (D : Obj P → Value P) (G : Index m → Obj P → Value P)
    (full : Bool) (φ : Existential FiniteHeight.Entry) : Prop where
  graph : ∃ E : Obj P, ∀ x y, Same p (bSet.pair x y ∈ᴮ E) (earlier G x y)
  domain : ∀ x y q, q ≤ p → (earlier G x y).atCond q → (D x ⊓ D y).atCond q
  strict : ∀ x y q, q ≤ p → (earlier G x y).atCond q → (x =ᴮ y)ᶜ.atCond q
  trans : ∀ x y z q, q ≤ p → (earlier G x y).atCond q → (earlier G y z).atCond q →
    (earlier G x z).atCond q
  linear : ∀ x y q, q ≤ p → (D x ⊓ D y).atCond q →
    (earlier G x y ⊔ (x =ᴮ y ⊔ earlier G y x)).atCond q
  least : ∀ S : Obj P → Value P, ∀ q ≤ p, (⨆ x, D x ⊓ S x).atCond q →
    (⨆ x, D x ⊓ Least G S x).atCond q
  type : ∃ (B : Index m → Obj P → Value P) (E : Obj P), ListAt p D B ∧
    (∀ b x, Same p (bSet.pair b x ∈ᴮ E) (enumerated B b x)) ∧
    ∀ i j x y q, q ≤ p → (B i x).atCond q → (B j y).atCond q →
      ((x =ᴮ y).atCond q ↔ i = j) ∧ ((earlier G x y).atCond q ↔ i < j)
  good : ∀ A, Same p (query m A (Prefix.formula φ) (fun _ => ⊤)) (segment D G A)
  compare : ∀ x y q, q ≤ p → (hereditary (base (m+1)) x).atCond q →
    (hereditary (base (m+1)) y).atCond q →
    let H := hereditary (P := P) (base (m+1))
    ((comparison m (Catalog.positive full φ) H x y).atCond q ↔ (earlier G x y).atCond q) ∧
    ((comparison m (Catalog.negative full φ) H x y).atCond q ↔ (earlier G x y)ᶜ.atCond q)

theorem ListAt.good (a : ListAt p D G) (c : Certified p G φ) (lev : FiniteLevels P)
    (cap : Collects (base m) P) {full : Bool} (scope : InScope p m D full) :
    GoodAt p D G full φ := by
  have bound := fun x q l h => a.bounded c cap (x := x) (q := q) l h
  obtain ⟨B,k,o⟩ := a.order_type cap
  obtain ⟨E,eq⟩ := k.as_function bound
  refine ⟨a.as_relation bound,fun _ _ _ l => a.typed l,fun _ _ _ l => a.different l,
    fun _ _ _ _ l => a.transitive l,fun _ _ _ l h => a.total l h.1 h.2,
    fun S _ l => a.least l S,⟨B,E,k,eq,o⟩,a.segments c lev cap (fun _ _ => rfl),
    fun _ _ _ l => a.signs c lev cap scope l⟩

theorem forced_power_order (lev : FiniteLevels P) (cap : Collects (base m) P)
    (h : forcedAt p (overH m (sentence F))) :
    GoodAt p (powerDomain m) (powerRow F) false (Lookup.project F) :=
  ((responds_of_levels lev cap h).power_list cap).good (power_certified lev cap)
    lev cap (fun _ _ _ _ _ _ => Iff.rfl)

end Continuum.FiniteHeight.Template.Boolean
end
