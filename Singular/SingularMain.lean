import SingularForcedLists
/-! One syntax object, two ordinary orders, top Boolean truth, the closed
power scheme and both Boolean good orders on the same small preorder. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.SingularHeight
open Continuum SmallName Internal Language Value Cardinal Ordinal Godel SingularProduct
open FiniteHeight.Transfinite
open ForcedOrders (formula space row)
open Fol

def BothForced (P : Type) [Preorder P] [Nonempty P] :=
  (∀ x : Obj P, space true x = hereditary (aleph (ω+1)) x) ∧
  (∀ x : Obj P, space false x = (x ∈ᴮ bSet.bv_powerset (ground P K.ord))) ∧
  ∃ G : Bool → Positions ω → Obj P → Value P, ∀ full p,
    GoodAt p (space full) (G full) full (formula full)

def FullWitness (φ : PiTwo Ask Reply) (P : Type) [Preorder P] :=
  Witness φ P ∧ ∃ _inst : Nonempty P, BothForced P

theorem bothForced {T : Trees} [Nonempty (Visible T)] (l : Recipe.GroundL)
    (c : Read.Catalogue Rows.queries T) (pr : Properties T) : BothForced (Visible T) := by
  refine ⟨fun x => (ForcedOrders.domainEqH (collectVisible pr) x).symm,?_,row T,
    ForcedOrders.good l c pr⟩
  intro x
  apply Value.ext
  intro p
  rw [← le_cone,← le_cone,bSet.mem_powerset_iff]
  rfl

theorem concrete (l : Recipe.GroundL) (p : Published) :
    ∃ T : Trees, Forest T ∧ (∀ n i, (T n i).Normal) ∧ Read.Catalogue Rows.queries T ∧
      FullWitness tau (Visible T) := by
  obtain ⟨T,f,n,c,w⟩ := witnessed l p
  have pr := forForest (groundArithmetic l) (atLimit l) f n
  let _ := pr.1
  exact ⟨T,f,n,c,w,pr.1,bothForced l c pr⟩

def CanForce (φ : PiTwo Ask Reply) :=
  ∃ P : Type, ∃ _ord : Preorder P, FullWitness φ P

theorem localGround :
    Consequences tau ∧ (Recipe.GroundL → Published → CanForce tau) := by
  refine ⟨conclusions,fun l p => ?_⟩
  obtain ⟨T,_,_,_,w⟩ := concrete l p
  exact ⟨Visible T,inferInstance,w⟩

theorem main :
    Consequences tau ∧ (InL → Published → CanForce tau) :=
  ⟨conclusions,fun l => localGround.2 (fun x _ => l x)⟩

theorem singularTheorem :
    ∃ φ : PiTwo Ask Reply, Consequences φ ∧ (InL → Published → CanForce φ) :=
  ⟨tau,main⟩

end Singular.SingularHeight
end
