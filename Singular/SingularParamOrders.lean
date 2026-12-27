import SingularParamTruth
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Param
open Continuum SmallName Internal Language Value Cardinal Godel
open Language.Matrix (block)
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
    {U E : Type} [Fintype U] [Fintype E]

open SingularProduct.Moving Preparation Batch
variable {R : Type} [Preorder R] {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {w : Wiring κ R (Columns κ)} {u : Zone κ}
def Realized (κ : Cardinal.{0}) (P : Type) [Preorder P] :=
  ∃ _ne : Nonempty P, #P ≤ Order.succ κ ∧ (⊥ : Value P) < ⊤ ∧
    Fol.all_forced_in ⊤ (_root_.V (Value P)) ZFC ∧ Preserved P κ ∧
    SingularProduct.RegularIn (Order.succ κ) P ∧
    (∀ x : Obj P, ∀ p : P, (x ∈ᴮ SmallName.domain κ P).atCond p ↔ HereditaryAt κ x p) ∧
    phi.boolean (SmallName.ground P κ.ord) = ⊤

theorem realized (L : Singular.LocalGround κ) (sep : Sep R) (r : Result S T w)
    (sm : #R ≤ S.width 0) (c : Literal u S T w) : Realized κ (Stage S T w) := by
  let _ := r.present
  exact ⟨r.present,r.size,bot_lt_top,r.zfc _,Fresh.keeps r sm,Fresh.regular r sm,
    domain_characterization S.infκ (Fresh.capacity r sm),forced L sep r sm c⟩

theorem realizations (L : Singular.LocalGround κ) (input : Published κ)
    (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀) :
    ∃ T : SingularProduct.Moving.Table κ, Sound T ∧ Chosen s T ∧
      (∃ S : Scale κ, ∃ w : Wiring κ Unit (Columns κ), Realized κ (Stage S T w) ∧ SingularProduct.Model (Stage S T w)) ∧
      ∀ R : Type, ∀ _ord : Preorder R, ∀ _non : Nonempty R, #R < κ →
        Relative (baseProjection R) ∧ EqualValues (baseProjection R) ∧
        (∀ x : Value R, ∃ y, BooleanTest.pull (baseProjection R) y = x) ∧
        ∃ _ne : Nonempty (Base R), ∃ S : Scale κ, #(Base R) < S.width 0 ∧
          ∃ w : Wiring κ (Base R) (Columns κ), Factor S T (separated R) w ∧ Realized κ (Stage S T w) := by
  let u : Zone κ := ⟨s,c.symm.trans_lt s.cof_ord_lt⟩
  obtain ⟨T,g,a,_,⟨S,w,r,read,m⟩,h⟩ := readForcings L input u c
  have b : #Unit ≤ S.width 0 := mk_lt_aleph0.le.trans (S.wide _).le
  have sep : Sep Unit := fun _ _ _ => le_of_eq (Subsingleton.elim _ _)
  refine ⟨T,g,a,⟨S,w,realized L sep r b read,m⟩,?_⟩
  intro Q ord non sm
  obtain ⟨j,k,e,n,D,d,v,f,t⟩ := h Q ord non sm
  exact ⟨j,k,e,n,D,d,v,f,realized L (separated Q) f.1 d.le t⟩

end Singular.Wide.Param
end
