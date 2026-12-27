import SingularPrepareBand
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


open SingularProduct.Moving.Bound
variable {R : J → Y → Prop}

open First (Ceiling FirstLimit step band)
variable {j : ℕ} {δ : Ordinal.{0}}

open SingularProduct.Moving (Base baseProjection sameBase)
variable {Q : Type} [Preorder Q]

theorem respect (π : Projection P Q) {p q : P}
    (h : cone p ≤ cone q) : cone (π.proj p) ≤ cone (π.proj q) := by
  apply le_cone.mpr
  intro t l
  obtain ⟨u,k,e⟩ := π.lift p t l
  obtain ⟨v,d,r⟩ := (le_cone.mp h) u k
  exact ⟨_,(π.mono d).trans e,π.mono r⟩

def factorMap (π : Projection P Q) (b : Base P) : Base Q :=
  (baseProjection Q).proj (Classical.choose b.property |> π.proj)

theorem commute (π : Projection P Q) (p : P) :
    factorMap π ((baseProjection P).proj p) = (baseProjection Q).proj (π.proj p) := by
  let b := (baseProjection P).proj p
  have e : cone (Classical.choose b.property) = cone p := Classical.choose_spec b.property
  exact Subtype.ext (le_antisymm (respect π e.le) (respect π e.ge))

def descend (π : Projection P Q) : Projection (Base P) (Base Q) where
  proj := factorMap π
  mono := by
    rintro ⟨_,p,rfl⟩ ⟨_,q,rfl⟩ l
    change factorMap π ((baseProjection P).proj p) ≤ factorMap π ((baseProjection P).proj q)
    rw [commute,commute]
    exact respect π l
  lift := by
    rintro ⟨_,p,rfl⟩ ⟨_,q,rfl⟩ h
    change (baseProjection Q).proj q ≤ factorMap π ((baseProjection P).proj p) at h
    rw [commute] at h
    obtain ⟨v,k,d⟩ := (baseProjection Q).lift _ _ h
    obtain ⟨u,l,e⟩ := π.lift p v k
    refine ⟨(baseProjection P).proj u,(baseProjection P).mono l,?_⟩
    rw [commute]
    exact ((baseProjection Q).mono e).trans d

theorem descSurj {π : Projection P Q} (s : Function.Surjective π.proj) :
    Function.Surjective (descend π).proj := by
  rintro ⟨_,q,rfl⟩
  obtain ⟨p,rfl⟩ := s q
  exact ⟨_,commute π p⟩

theorem descExact (inf : ℵ₀ ≤ ν) (lt : ν ≤ Δ) (reg : RegularIn ν P)
    (sz : #(Cond P ν Δ) ≤ Δ) (c : Base (Cond P ν Δ)) (α : Ordinal.{0}) :
    Possible α.ToType R c ↔
      Possible (stretch ν Δ α).ToType R ((descend (proj P ν Δ)).proj c) := by
  obtain ⟨_,t,rfl⟩ := c
  change Possible α.ToType R ((baseProjection _).proj t) ↔
    Possible _ R (factorMap _ ((baseProjection _).proj t))
  rw [commute,← base_iff,← base_iff]
  exact precise inf lt reg sz t α R

end Singular.Wide.Prepare
end
