import SingularWideLiteral
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide
open Continuum SmallName Internal Language Cardinal Godel Zone
open SingularProduct.Moving
variable {κ : Cardinal.{0}} {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {R : Type} [Preorder R] {u : Zone κ} {w : Wiring κ R (Columns κ)}

def Literal (u : Zone κ) (S : Scale κ) (T : SingularProduct.Moving.Table κ)
    (w : Wiring κ R (Columns κ)) :=
  ∀ _ne : Nonempty (Stage S T w),
    Packed κ (u.record ((select w).stored S T)) ∧
    ∀ α : Type, ∀ k m a : α, ∀ v : α → Obj (Stage S T w),
      v k = Zone.domain κ (Stage S T w) → v m = BoolSet.name (Stage S T w) (site κ) →
      ∀ p : Stage S T w, (truth (Read.validM queries k m a) v).atCond p ↔
        (v a =ᴮ u.record ((select w).stored S T)).atCond p

theorem reads (c : Catalogue u T queries) (r : Result S T w) : Literal u S T w :=
  fun _ => ⟨u.recordPacked _,fun _ => literal c _ r.exact.valid r.exact.only⟩

theorem readForcings (L : Singular.LocalGround κ) (input : Published κ)
    (u : Zone κ) (c : κ.ord.cof = ℵ₀) :
    ∃ T : SingularProduct.Moving.Table κ, Sound T ∧ Chosen u.singular T ∧ Catalogue u T queries ∧
      (∃ S : Scale κ, ∃ w : Wiring κ Unit (Columns κ), Result S T w ∧ Literal u S T w ∧ SingularProduct.Model (Stage S T w)) ∧
      ∀ R : Type, ∀ _ord : Preorder R, ∀ _non : Nonempty R, #R < κ →
        Relative (baseProjection R) ∧ EqualValues (baseProjection R) ∧
        (∀ x : Value R, ∃ y, BooleanTest.pull (baseProjection R) y = x) ∧
        ∃ _ne : Nonempty (Base R), ∃ S : Scale κ, #(Base R) < S.width 0 ∧
          ∃ w : Wiring κ (Base R) (Columns κ), Factor S T (separated R) w ∧ Literal u S T w := by
  have l := localL L u.singular c
  obtain ⟨T,g,a⟩ := canonical u.singular l (SingularProduct.Moving.ground L) input
  have m := catalogue u l L a
  have b : #Unit ≤ ℵ₀ := mk_lt_aleph0.le
  obtain ⟨S,_,w,r⟩ := construct L g u.singular c (b.trans_lt u.big)
  refine ⟨T,g,a,m,⟨S,w,r,reads m r,model r b⟩,?_⟩
  intro R ord non size
  have h : Nonempty (Base R) := Nonempty.map (baseProjection R).proj non
  obtain ⟨J,e,w',f⟩ := factor L g u.singular c ((baseSmall R).trans_lt size) (separated R)
  exact ⟨(sameBase R).1,(sameBase R).2,baseValues,h,J,e,w',f,reads m f.1⟩

end Singular.Wide
end
