import Continuum.SurvivingCardinal
import Continuum.UnifiedConsequences

/-! # The fixed existential formula orders the entire hereditary structure -/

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

variable {κ μ : Cardinal.{0}} {ψ : Existential FiniteHeight.Entry}

open ListAt
variable {n : ℕ}

def restrictedComparison (m : ℕ) (φ : Existential FiniteHeight.Entry) (x y : Obj P) :=
  let H := hereditary (P := P) (base (m+1))
  H x ⊓ (H y ⊓ comparison m φ H x y)

structure LocalWellOrder (P : Type) [Preorder P] [Nonempty P] (m : ℕ)
    (φ : Existential FiniteHeight.Entry) : Prop where
  graph : ∃ E : Obj P, ∀ x y, bSet.pair x y ∈ᴮ E = restrictedComparison m φ x y
  strict : ∀ x y : Obj P, restrictedComparison m φ x y ≤ (x =ᴮ y)ᶜ
  trans : ∀ x y z : Obj P, restrictedComparison m φ x y ⊓ restrictedComparison m φ y z ≤
    restrictedComparison m φ x z
  linear : ∀ x y : Obj P, hereditary (base (m+1)) x ⊓ hereditary (base (m+1)) y ≤
    restrictedComparison m φ x y ⊔ (x =ᴮ y ⊔ restrictedComparison m φ y x)
  least : ∀ S : Obj P → Value P, (⨆ x, hereditary (base (m+1)) x ⊓ S x) ≤
    ⨆ x, hereditary (base (m+1)) x ⊓ (S x ⊓ (⨆ y, S y ⊓ restrictedComparison m φ y x)ᶜ)

theorem local_eq (cap : Collects (base m) P)
    (w : ∀ p, GoodAt p (smallDomain m) G true φ) :
    restrictedComparison (P := P) m (Catalog.positive true φ) = earlier G := by
  funext x y
  apply Value.ext
  intro p
  constructor
  · intro h
    exact ((w p).compare x y p le_rfl h.1 h.2.1).1.mp h.2.2
  · intro h
    have a := (w p).domain x y p le_rfl h
    have hx : (hereditary (base (m+1)) x).atCond p := by rw [hereditary_eq cap]; exact a.1
    have hy : (hereditary (base (m+1)) y).atCond p := by rw [hereditary_eq cap]; exact a.2
    exact ⟨hx,hy,((w p).compare x y p le_rfl hx hy).1.mpr h⟩

theorem local_well_order (cap : Collects (base m) P)
    (w : ∀ p, GoodAt p (smallDomain m) G true φ) :
    LocalWellOrder P m (Catalog.positive true φ) := by
  have eq := local_eq cap w
  have d : hereditary (P := P) (base (m+1)) = smallDomain m := funext (hereditary_eq cap)
  constructor
  · have graph : ∀ p, ∃ E : Obj P, ∀ x y, Same p (bSet.pair x y ∈ᴮ E) (earlier G x y) :=
      fun p => (w p).graph
    let H := domain (base m) P
    refine ⟨binary H H (earlier G),fun x y => ?_⟩
    rw [eq]
    apply Value.ext
    intro p
    obtain ⟨E,e⟩ := graph p
    refine binary_mem ?_ (fun x y q l => (w p).domain x y q l)
    intro u v x y q l a b h
    exact (e x y q l).mp (mem_subst (pair_of_eq a b) (eq_refl _ _) ((e u v q l).mpr h))
  · rw [eq]
    exact fun x y p => (w p).strict x y p le_rfl
  · rw [eq]
    exact fun x y z p h => (w p).trans x y z p le_rfl h.1 h.2
  · rw [eq,d]
    exact fun x y p => (w p).linear x y p le_rfl
  · rw [eq,d]
    exact fun S p => (w p).least S p le_rfl

theorem holy_luecke (mc : Values.Jech615) (cb : Values.Jech32)
    {h : 3 ≤ n+2} (t : Preparation.TowerOutput h P) :
    LocalWellOrder P (n+1) (Unified.localOrder n h) :=
  local_well_order t.factors.collects (fun p => (orders_on_tower mc cb t p).2)

end Continuum.FiniteHeight.Template.Boolean
end
