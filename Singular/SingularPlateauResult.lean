import SingularPowers
/-! Strengthened over-L result with Boolean powers, actual ZFC, hereditary
domain and preservation for the same order. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.SingularHeight
open Continuum Language SmallName Internal Value Cardinal Ordinal Godel SingularProduct
open Fol

def Witness (φ : PiTwo Ask Reply) (P : Type) [Preorder P] :=
  ∃ _inst : Nonempty P, #P ≤ ℵ_ (ω+1) ∧ (⊥ : Value P) < ⊤ ∧
    all_forced_in ⊤ (_root_.V (Value P)) ZFC ∧ ExactPreservation P ∧
    (∀ (x : Obj P) (p : P), (x ∈ᴮ SmallName.domain K P).atCond p ↔ HereditaryAt K x p) ∧
    boolean_realize_sentence (_root_.V (Value P)) (Bound.closed φ) = ⊤ ∧
    (∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K →
      let a := bSet.bv_powerset (ground P ν.ord)
      let b := ground P (ℵ_ (ω+1)).ord
      Internal.compare a b = ⊤ ∧ Internal.compare b a = ⊤) ∧
    (∀ j : Option ℕ, boolean_realize_sentence (_root_.V (Value P)) (Powers.equality j) = ⊤)

theorem witnessed (l : Recipe.GroundL) (p : Published) :
    ∃ T : Trees, Forest T ∧ (∀ n i, (T n i).Normal) ∧ Read.Catalogue Rows.queries T ∧
      Witness tau (Visible T) := by
  obtain ⟨T,b,g,c,ne,size,nt,zfc,pr,domain,sat⟩ := visible l p
  have prop := forForest (groundArithmetic l) (atLimit l) b g
  refine ⟨T,b,g,c,ne,size,nt,zfc,pr,domain,sat,?_,Powers.plateau prop (atLimit l)⟩
  rw [← succ_aleph]
  exact Powers.powerValues prop (atLimit l)

theorem localTheorem :
    Consequences tau ∧ (Recipe.GroundL → Published →
      ∃ P : Type, ∃ _ord : Preorder P, Witness tau P) := by
  refine ⟨conclusions,fun l p => ?_⟩
  obtain ⟨T,_,_,_,m⟩ := witnessed l p
  exact ⟨Visible T,inferInstance,m⟩

theorem verifiedParts :
    Consequences tau ∧ (InL → Published →
      ∃ P : Type, ∃ _ord : Preorder P, Witness tau P) :=
  ⟨conclusions,fun l => localTheorem.2 (fun x _ => l x)⟩

theorem existsSentence :
    ∃ φ : PiTwo Ask Reply, Consequences φ ∧ (InL → Published →
      ∃ P : Type, ∃ _ord : Preorder P, Witness φ P) :=
  ⟨tau,verifiedParts⟩

end Singular.SingularHeight
end
