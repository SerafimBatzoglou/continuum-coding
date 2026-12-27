import SingularAdaptRecover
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

variable {s : R}
open Diagram (Extra Present)
open Continuum.Index (rank ofOrd rank_lt rank_ofOrd rank_inj)

variable {D : Extra Ground} {σ : Projection R (Board (panel D))} {f g h i : Path R}
variable {F : O → Path R} {M : O → O → R → Prop} {w : O}

open FiniteHeight (base Points)
open FiniteHeight.Tower.Eval (Bits Through)
open Iteration.Blocks (slot)
open Diagram (number number_unique)
open Iteration.Final (Same)

variable {π₁ : Projection R (Board book)} {u : Token} {v : Ix top} {j : Bool}

open Diagram (eq_of_sides side_congr)
variable {X : Name top R}

def Accepts (π₁ : Projection R (Board book)) (F : O → Path R) (f : Path R)
    (a : O) (X : Name top R) (r : R) :=
  ListAt π₁ F r ∧ Locates π₁ F f a r ∧
    ∀ v j, ∀ s ≤ r, (lit (X v) j).atCond s → (pathValue (decode π₁ F f v j)).atCond s

def Graph (π₁ : Projection R (Board book)) (a : O) (X : Name top R) : Value R :=
  Value.close fun r => ∃ F f, Accepts π₁ F f a X r

variable [Nonempty R] {A : Built top book R}

theorem Accepts.sound (q : Exact (see A)) (e : Accepts (see A) F f (rank u) X r) :
    ∀ v, Same r (X v) (A.outputs u v) :=
  fun v => eq_of_sides fun j t k z => (side_iff q e.1 e.2.1 v j t k).mp (e.2.2 v j t k z)

theorem genuine (q : Exact (see A)) (e : ∀ v, Same r (X v) (A.outputs u v)) :
    Accepts (see A) (path (see A)) (path (see A) (rank u)) (rank u) X r := by
  have z := complete q r
  have w := listedAt q (rank_lt u) r
  exact ⟨z,w,fun v j t k b => (side_iff q z w v j t k).mpr (side_congr (e v) j k b)⟩

theorem graph_iff (q : Exact (see A)) :
    (Graph (see A) (rank u) X).atCond r ↔ ∀ v, Same r (X v) (A.outputs u v) := by
  constructor
  · intro h v t k
    apply eq_of_sides (r := r) _ t k
    intro j s l m
    apply Value.regular
    intro w b
    obtain ⟨z,g,F,f,p⟩ := h w (b.trans l)
    exact ⟨z,g,side_congr (p.sound q v) j le_rfl (Value.down _ (g.trans b) m)⟩
  intro e s l
  exact ⟨s,le_rfl,_,_,genuine q (fun v t k => e v t (k.trans l))⟩


end Singular.Signal.Adapt
end
