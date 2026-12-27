import SingularBooleanLists
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.BooleanOrders
open Continuum SmallName Internal Language Value Cardinal Godel BoolSet
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem t_eq t_neg)
open FiniteHeight.Transfinite
open SingularProduct.Moving (Stage Scale Wiring Columns select Sep Result)
variable {P : Type} [Preorder P] [Nonempty P] {α : Type} {p q : P}
    {x y z U : Obj P} {A B C : Z} {δ : Ordinal.{0}}

open BooleanTest.Game
open FiniteHeight.Template.Boolean (truth_sub small_mono read_vec give_vec)
open ForcedOrders (chooseM emptyN)

open SingularProduct.Moving
variable {κ : Cardinal.{0}} {R : Type} [Preorder R] {S : Scale κ}
    {T : SingularProduct.Moving.Table κ} {w : Wiring κ R (Columns κ)}

def BothAt (δ : Ordinal.{0}) (P : Type) [Preorder P] [Nonempty P] :=
  (∀ x : Obj P, space δ true x = hereditary (aleph (δ+1)) x) ∧
  (∀ x : Obj P, space δ false x = (x ∈ᴮ bSet.bv_powerset (topSet P δ))) ∧
  ∃ G : Bool → Positions δ → Obj P → Value P, ∀ full p,
    GoodAt p (space δ full) (G full) full (formula full)

theorem bothAt {S : Scale (aleph δ)} {T : SingularProduct.Moving.Table (aleph δ)}
    {w : Wiring (aleph δ) R (Columns (aleph δ))} [Nonempty (Stage S T w)]
    (L : Singular.LocalGround (aleph δ)) (r : Param.Ready S T w) : BothAt δ (Stage S T w) := by
  refine ⟨fun x => (domainEqH (Fresh.capacity r.order r.small) x).symm,?_,
    row (S := S) (T := T) (σ := w),good L r⟩
  intro x
  apply Value.ext
  intro p
  rw [← le_cone,← le_cone,bSet.mem_powerset_iff]
  rfl

structure Witness (S : Scale κ) (T : SingularProduct.Moving.Table κ)
    (w : Wiring κ R (Columns κ)) : Prop where
  ready : Param.Ready S T w
  orders : ∀ _ne : Nonempty (Stage S T w),
    ∃ δ, aleph δ = κ ∧ BothAt δ (Stage S T w)

theorem witness (L : Singular.LocalGround κ) (r : Param.Ready S T w) : Witness S T w := by
  refine ⟨r,?_⟩
  obtain ⟨δ,e⟩ := mem_range_aleph_iff.mpr S.infκ
  subst κ
  exact fun _ => ⟨δ,rfl,bothAt L r⟩

def Available (κ : Cardinal.{0}) (s : κ.IsSingular) :=
    ∃ T : SingularProduct.Moving.Table κ, Sound T ∧ Chosen s T ∧
      (∃ S : Scale κ, ∃ w : Wiring κ Unit (Columns κ), Witness S T w ∧ SingularProduct.Model (Stage S T w)) ∧
      ∀ R : Type, ∀ _ord : Preorder R, ∀ _non : Nonempty R, #R < κ →
        Relative (baseProjection R) ∧ EqualValues (baseProjection R) ∧
        (∀ x : Value R, ∃ y, BooleanTest.pull (baseProjection R) y = x) ∧
        ∃ _ne : Nonempty (Base R), ∃ S : Scale κ, #(Base R) < S.width 0 ∧
          ∃ w : Wiring κ (Base R) (Columns κ), Factor S T (separated R) w ∧ Witness S T w

theorem uniformLocal :
    (∀ κ : Cardinal.{0}, ∀ inf : ℵ₀ ≤ κ, Param.Conclusions inf) ∧
    (∀ κ : Cardinal.{0}, Singular.LocalGround κ → ∀ s : κ.IsSingular, κ.ord.cof = ℵ₀ →
      Published κ → Available κ s) := by
  refine ⟨Param.parameterized.1,?_⟩
  intro κ L s c d
  obtain ⟨T,g,a,⟨S,w,r,m⟩,h⟩ := Param.parameterizedLocal.2 κ L s c d
  refine ⟨T,g,a,⟨S,w,witness L r,m⟩,?_⟩
  intro Q ord non sm
  obtain ⟨j,k,e,n,D,f,v,t,z⟩ := h Q ord non sm
  exact ⟨j,k,e,n,D,f,v,t,witness L z⟩

theorem uniform :
    (∀ κ : Cardinal.{0}, ∀ inf : ℵ₀ ≤ κ, Param.Conclusions inf) ∧
    (SingularHeight.InL → ∀ κ : Cardinal.{0}, ∀ s : κ.IsSingular, κ.ord.cof = ℵ₀ →
      Published κ → Available κ s) :=
  ⟨uniformLocal.1,fun L κ => uniformLocal.2 κ (LocalGround.ofL L)⟩

end Singular.Wide.BooleanOrders
end
