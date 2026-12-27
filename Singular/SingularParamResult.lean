import SingularParamPowers
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Param
open Continuum SmallName Internal Language Value Cardinal Godel
open Language.Matrix (block)
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
    {U E : Type} [Fintype U] [Fintype E]

open SingularProduct.Moving
variable {R : Type} [Preorder R] {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {w : Wiring κ R (Columns κ)}

structure Ready (S : Scale κ) (T : SingularProduct.Moving.Table κ)
    (w : Wiring κ R (Columns κ)) : Prop where
  sep : Sep R
  small : #R ≤ S.width 0
  order : Result S T w
  reads : Literal (Tickets.zone S) S T w
  truth : Realized κ (Stage S T w)
  powers : ∀ _ne : Nonempty (Stage S T w), Plateau κ (Stage S T w)

theorem ready (L : Singular.LocalGround κ) (c : κ.ord.cof = ℵ₀) (sep : Sep R)
    (r : Result S T w) (sm : #R ≤ S.width 0) (d : Literal (Tickets.zone S) S T w) :
    Ready S T w :=
  ⟨sep,sm,r,d,realized L sep r sm d,fun _ => powerValues L r sm c⟩

def Available (κ : Cardinal.{0}) (s : κ.IsSingular) :=
    ∃ T : SingularProduct.Moving.Table κ, Sound T ∧ Chosen s T ∧
      (∃ S : Scale κ, ∃ w : Wiring κ Unit (Columns κ), Ready S T w ∧ SingularProduct.Model (Stage S T w)) ∧
      ∀ R : Type, ∀ _ord : Preorder R, ∀ _non : Nonempty R, #R < κ →
        Relative (baseProjection R) ∧ EqualValues (baseProjection R) ∧
        (∀ x : Value R, ∃ y, BooleanTest.pull (baseProjection R) y = x) ∧
        ∃ _ne : Nonempty (Base R), ∃ S : Scale κ, #(Base R) < S.width 0 ∧
          ∃ w : Wiring κ (Base R) (Columns κ), Factor S T (separated R) w ∧ Ready S T w

theorem parameterizedLocal :
    (∀ κ : Cardinal.{0}, ∀ inf : ℵ₀ ≤ κ, Conclusions inf) ∧
    (∀ κ : Cardinal.{0}, Singular.LocalGround κ → ∀ s : κ.IsSingular, κ.ord.cof = ℵ₀ →
      Published κ → Available κ s) := by
  refine ⟨fun _ => conclusions,?_⟩
  intro κ L s c input
  let u : Zone κ := ⟨s,c.symm.trans_lt s.cof_ord_lt⟩
  obtain ⟨T,g,a,_,⟨S,w,r,read,m⟩,h⟩ := readForcings L input u c
  have b : #Unit ≤ S.width 0 := mk_lt_aleph0.le.trans (S.wide _).le
  have sep : Sep Unit := fun _ _ _ => le_of_eq (Subsingleton.elim _ _)
  refine ⟨T,g,a,⟨S,w,ready L c sep r b read,m⟩,?_⟩
  intro Q ord non sm
  obtain ⟨j,k,e,n,D,d,v,f,t⟩ := h Q ord non sm
  exact ⟨j,k,e,n,D,d,v,f,ready L c (separated Q) f.1 d.le t⟩


theorem parameterized :
    (∀ κ : Cardinal.{0}, ∀ inf : ℵ₀ ≤ κ, Conclusions inf) ∧
    (SingularHeight.InL → ∀ κ : Cardinal.{0}, ∀ s : κ.IsSingular, κ.ord.cof = ℵ₀ →
      Published κ → Available κ s) :=
  ⟨parameterizedLocal.1,fun L κ => parameterizedLocal.2 κ (LocalGround.ofL L)⟩

end Singular.Wide.Param
end
