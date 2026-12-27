import SingularAdaptWidth
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open Singular.Wide.First (band bandSing bandCof baseLt step stepLt nextStep zeroStep reaches)
open StationaryName
open Diagram (O)
variable {n m : ℕ}

variable {a b d x y z : O}

def filled (H : Hits P κ J) (c : J) (i : Ix κ) (j : J) : Value P :=
  Value.close fun p => (H.R i j).atCond p ∨
    (j = c ∧ ∀ q ≤ p, ∀ k, ¬(H.R i k).atCond q)

theorem filled_single (H : Hits P κ J) (c : J) (i : Ix κ) (j k : J)
    (fj : (filled H c i j).atCond p) (fk : (filled H c i k).atCond p) : j = k := by
  obtain ⟨q,l,e⟩ := fj p le_rfl
  obtain ⟨r,m,t⟩ := fk q l
  rcases e with e|⟨rfl,h⟩
  · have g := (H.R i j).down m e
    rcases t with t|t
    · exact H.single _ _ _ _ g t
    exact (t.2 r le_rfl j g).elim
  rcases t with t|t
  · exact (h r m _ t).elim
  exact t.1.symm

theorem fills_at (H : Hits P κ J) (c : J) (i : Ix κ) (j : J)
    (t : (H.R i j).atCond p) : (filled H c i j).atCond p :=
  fun q l => ⟨q,le_rfl,.inl ((H.R i j).down l t)⟩

theorem filled_left (H : Hits P κ J) (c : J) (i : Ix κ) (p : P) :
    ∃ q ≤ p, ∃ j, (filled H c i j).atCond q := by
  by_cases h : ∃ q ≤ p, ∃ j, (H.R i j).atCond q
  · obtain ⟨q,l,j,t⟩ := h
    exact ⟨q,l,j,fills_at H c i j t⟩
  exact ⟨p,le_rfl,c,fun q l => ⟨q,le_rfl,.inr ⟨rfl,
    fun t m k e => h ⟨t,m.trans l,k,e⟩⟩⟩⟩

theorem filled_right (H : Hits P κ J) (c j : J) (p : P) :
    ∃ q ≤ p, ∃ i, (filled H c i j).atCond q := by
  obtain ⟨q,l,i,t⟩ := H.onto j p
  exact ⟨q,l,i,fills_at H c i j t⟩


end Singular.Signal.Adapt
end
