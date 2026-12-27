import SingularParam
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Tickets
open Continuum SmallName Internal Language Value Cardinal Godel
open SingularProduct.Moving (Tag Scale Wiring Columns Stage Book signed select Sep)
open Recipe (decision demand fires activeM activeAt unfoldFires joinEmpty joinOne joinTwo)
variable {κ : Cardinal.{0}} {S : Scale κ} {T : SingularProduct.Moving.Table κ}
    {R : Type} [Preorder R] {σ : Wiring κ R (Columns κ)}
    {α : Type} {U B D : Z}

open Read Shared BoolSet
open SingularProduct.Moving (Result)
open SmallName.Compiled (t_eq t_neg)
open Language.Matrix (add add_some add_none)
open SmallName.Compiled (t_and t_mem)
variable [Nonempty (Stage S T σ)] {I J : Type} {p : Stage S T σ}

variable {u : Zone κ} {P : Type} [Preorder P] [Nonempty P]

open SingularProduct.Moving (Sep)
def bundle (inf : ℵ₀ ≤ κ) (e t h : Candidates κ P) : Candidates κ P :=
  let f : Fin 3 → Candidates κ P := ![e,t,h]
  ⟨family (Subtype.val ∘ f),Packed.of_family inf _ (mk_lt_aleph0.le.trans inf)
    (fun i => (f i).property)⟩

theorem bundleIn (inf : ℵ₀ ≤ κ) (e t h : Candidates κ P) (p : P) :
    (e.val ∈ᴮ (bundle inf e t h).val).atCond p ∧ (t.val ∈ᴮ (bundle inf e t h).val).atCond p ∧
    (h.val ∈ᴮ (bundle inf e t h).val).atCond p := by
  let f : Fin 3 → Candidates κ P := ![e,t,h]
  have inside := fun i => family_entry (Subtype.val ∘ f) i p
  exact ⟨inside 0,inside 1,inside 2⟩


def Supply (κ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] :=
  ∀ x y X : Candidates κ P, ∀ p : P, ∃ q ≤ p, ∃ m z a b : Candidates κ P,
    (z.val ⊆ᴮ ground P Ordinal.omega0).atCond q ∧ ((z.val ∈ᴮ X.val)ᶜ).atCond q ∧
    ∀ α : Type, ∀ k m' a' x' y' b' : α, ∀ v : α → Obj P,
      v k = Zone.domain κ P → v m' = m.val → v a' = a.val → v x' = x.val →
      v y' = y.val → v b' = b.val →
      (truth (joint queries Recipe.receipt k m' a' x' y' b') v).atCond q

theorem supply (sep : Sep R) (L : Singular.LocalGround κ) (r : Result S T σ)
    (sm : #R ≤ S.width 0) (c : Literal u S T σ) : Supply κ (Stage S T σ) := by
  intro x y X p
  have inf := S.infκ
  obtain ⟨z,hz⟩ := Fresh.newReal r sm X
  obtain ⟨q,d,h,hc⟩ := covers sep L (Fresh.capacity r sm) x p
  obtain ⟨t,sz,cert⟩ := mark inf
  let emp : Candidates κ (Stage S T σ) := ⟨_,BoolSet.packed inf (smallEmpty inf)⟩
  let tr : Candidates κ (Stage S T σ) := ⟨_,BoolSet.packed inf sz⟩
  let m : Candidates κ (Stage S T σ) := ⟨_,BoolSet.packed inf (siteSmall inf)⟩
  let a : Candidates κ (Stage S T σ) := ⟨_,(c _).1⟩
  refine ⟨q,d,m,z,a,bundle inf emp tr h,(hz q).1,(hz q).2,?_⟩
  intro α k m' a' x' y' b' v ek em ea ex _ eb
  have b := bundleIn inf emp tr h q
  apply jointAt Recipe.receipt c _ _ _ _ _ _ _ ek em ea _ t h.val cert
  · rw [ex]
    exact hc
  · rw [eb]
    exact b.1
  · rw [eb]
    exact b.2.1
  · rw [eb]
    exact b.2.2

end Singular.Wide.Tickets
end
