import Continuum.CompositeIteration
import Continuum.ChosenLength

/-! # The coding test on a region where the length and Cohen coordinates are fixed -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation

variable {B : Set Mu} {X I : Type} [LinearOrder I] [WellFoundedLT I]
    {T : Trees (WithCohen B X) I}

abbrev Selected (D : Plan T) (a : Value (A.SplitOrder B)) :=
  Region (compose D.initial (toA B X)) a

def selectedTail (D : Plan T) (a : Value (A.SplitOrder B)) :
    Projection (Selected D a) (WithCohen B X) :=
  compose (forgetRegion _ _) D.initial

def chosenFirst (D : Plan T) (a : Value (A.SplitOrder B)) :
    Projection (Selected D a) (A.SplitOrder B) :=
  compose (selectedTail D a) (toA B X)

def localIteration (D : Plan T) (a : Value (A.SplitOrder B))
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (cc : (selectedTail D a).QuotientCC ℵ₁) :
    LocalLevels B X I (Selected D a) where
  π := chosenFirst D a
  rel := compose_cc (product_quotient B X) cc
  cc := split_cc ch (compose_cc (product_quotient B X) cc)
  levels := restrictedMaps _ a D.levels
  realize γ q r h := restricted_realize D.levels (Whole.head _ _ _) (first_at_level D) γ q r h
  fixes γ p := congrArg (pull (forgetRegion _ a)) (first_at_level D γ p)

theorem local_iteration_exact (D : Plan T) (a : Value (A.SplitOrder B)) [Nonempty (Selected D a)]
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (cc : (selectedTail D a).QuotientCC ℵ₁) :
    UniformAt B (Selected D a) :=
  (localIteration D a ch cc).exact ch (compose (selectedTail D a) (toQ B X))

end Continuum.Iteration.Prescribe
end
