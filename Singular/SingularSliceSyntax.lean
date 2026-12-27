import SingularTwice
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read

variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e f g : W → Z}
set_option maxHeartbeats 1800000

theorem synDeck (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d) :
    Built v (fun w => Deck (a w) (b w) (c w) (d w)) := by
  unfold Deck
  repeat' nodeStep

theorem synAlong (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) (u : Term v f) :
    Built v (fun w => Along (a w) (b w) (c w) (d w) (e w) (f w)) := by
  unfold Along
  repeat' nodeStep

theorem synMeet (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) (u : Term v f) (z : Term v g) :
    Built v (fun w => Meet (a w) (b w) (c w) (d w) (e w) (f w) (g w)) := by
  unfold Meet
  repeat' nodeStep

theorem synExtra (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) (u : Term v f) :
    Built v (fun w => Extra (a w) (b w) (c w) (d w) (e w) (f w)) := by
  unfold Extra
  repeat' nodeStep

theorem synExtraMeet (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) (u : Term v f) (z : Term v g) :
    Built v (fun w => ExtraMeet (a w) (b w) (c w) (d w) (e w) (f w) (g w)) := by
  unfold ExtraMeet
  repeat' nodeStep

theorem synIndependent (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) :
    Built v (fun w => IndependentM (a w) (b w) (c w) (d w) (e w)) := by
  unfold IndependentM
  repeat' first | apply synDeck | apply synMeet | apply synSupport | nodeStep

theorem synTwice (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) :
    Built v (fun w => Twice (a w) (b w) (c w) (d w) (e w)) := by
  unfold Twice
  repeat' first
    | apply synDeck | apply synMeet | apply synSupport | apply synAlong
    | apply synExtra | apply synExtraMeet | nodeStep

def Test (M t r L P : Z) :=
  (∀ i ∈ M, Label M t i → Basic r L P i ∧ Shape r L P i ∧ Complete M t r L P i) ∧
    IndependentM M t r L P ∧ Twice M t r L P

theorem synTest (i : Term v a) (j : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) :
    Built v (fun w => Test (a w) (b w) (c w) (d w) (e w)) := by
  unfold Test
  repeat' first
    | apply synBasic | apply synShape | apply synComplete
    | apply synIndependent | apply synTwice | rowStep

end Singular.Rows
end
