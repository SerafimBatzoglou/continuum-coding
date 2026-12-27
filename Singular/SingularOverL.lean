import SingularPublished
/-! First combined forceability endpoint. Both sides use the fixed sentence
with the closed catalogue and direct coverage by translated names. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.SingularHeight
open Continuum Language SmallName Internal Value Cardinal Ordinal Godel SingularProduct

def tau : PiTwo Ask Reply := Recipe.sentence Rows.queries
def Determines (φ : PiTwo Ask Reply) :=
  φ.holds (Rel (Height.At (ℵ_ (ω+1)))) →
    ∀ ν : Cardinal.{0}, ℵ₀ ≤ ν → ν ≤ K → 2 ^ ν = ℵ_ (ω+1)

def Realizes (φ : PiTwo Ask Reply) (P : Type) [Preorder P] :=
  ∃ _inst : Nonempty P, #P ≤ ℵ_ (ω+1) ∧ (⊥ : Value P) < ⊤ ∧
    Fol.all_forced_in ⊤ (_root_.V (Value P)) ZFC ∧ ExactPreservation P ∧
    (∀ (x : Obj P) (p : P), (x ∈ᴮ SmallName.domain K P).atCond p ↔ HereditaryAt K x p) ∧
    Fol.boolean_realize_sentence (_root_.V (Value P)) (Bound.closed φ) = ⊤

def Forceable (φ : PiTwo Ask Reply) := ∃ P : Type, ∃ _ord : Preorder P, Realizes φ P
def InL := ∀ x : Z, ClassOf ∅ x

theorem implication : Determines tau := Recipe.plateau Rows.queries

theorem visible (l : Recipe.GroundL) (p : Published) :
    ∃ T : Trees, Forest T ∧ (∀ n i, (T n i).Normal) ∧ Read.Catalogue Rows.queries T ∧
      Realizes tau (Visible T) := by
  have a := groundArithmetic l
  obtain ⟨T,b,g,c⟩ := Rows.constructed l a (external p)
  exact ⟨T,b,g,c,(Recipe.instanceFor l a (atLimit l) b g c).2⟩

theorem onGround (l : Recipe.GroundL) (p : Published) : Forceable tau := by
  obtain ⟨T,_,_,_,m⟩ := visible l p
  exact ⟨Visible T,inferInstance,m⟩

theorem combined :
    Determines tau ∧ (InL → Published → Forceable tau) :=
  ⟨implication,fun l => onGround (fun x _ => l x)⟩

theorem existence :
    ∃ φ : PiTwo Ask Reply, Determines φ ∧ (InL → Published → Forceable φ) :=
  ⟨tau,combined⟩

end Singular.SingularHeight
end
