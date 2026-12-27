import SingularAdaptTree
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

def lifted (π₁ : Projection R (Board book)) (u : Token) (v : Ix top) (j : Bool) :
    Bits 1 R := castBits Grove.one_eq (along book π₁ (slot u (some v),j))

theorem lifted_at (k : Fin 3) (x y : Points 1) :
    (lifted π₁ u v j k x y).atCond r ↔ (cell u v j k x y).atCond (π₁.proj r).base := by
  unfold lifted along cell
  rw [cast_pull]
  rfl

abbrev see [Nonempty R] (A : Built top book R) := A.prior

theorem reading [Nonempty R] (A : Built top book R) (u : Token) (v : Ix top) (j : Bool) :
    pathValue (lifted (see A) u v j) = lit (A.outputs u v) j := by
  apply Value.ext
  intro r
  have e (p : R) : Nonempty (FiniteHeight.Tower.Eval.Through (lifted (see A) u v j) p) ↔
      (lit (A.outputs u v) j).atCond p := (cast_paths _ _).trans (A.paths u v j p)
  constructor
  · intro h
    apply Value.regular
    intro s k
    obtain ⟨t,l,g⟩ := h s k
    exact ⟨t,l,(e t).mp g⟩
  exact fun h s k => ⟨s,le_rfl,(e s).mpr (Value.down _ k h)⟩

theorem recover (q : Exact π₁) (e : ListAt π₁ F r) (g : Means π₁ f (rank u) r)
    (v : Ix top) (j : Bool) (k : Fin 3) (x y : Points 1) :
    Same r (decode π₁ F f v j k x y) (lifted π₁ u v j k x y) := by
  intro t l
  rw [decode_at,lifted_at,read_iff q (g.down l)
    ((e.all q (rank_lt v)).down l) ((e.all q (node_lt x)).down l)
    ((e.all q (node_lt y)).down l)]
  change (more (rank u) (rank v) (rank x) (rank y) (number j k)).atCond (π₁.proj t).base ↔ _
  rw [more_at]

variable [Nonempty R] {A : Built top book R}

theorem side_iff (q : Exact (see A)) (e : ListAt (see A) F r)
    (g : Locates (see A) F f (rank u) r) (v : Ix top) (j : Bool) :
    Same r (pathValue (decode (see A) F f v j)) (lit (A.outputs u v) j) := by
  have h := e.find q (rank_lt u) g
  have w : pathValue (lifted (see A) u v j) = lit (A.outputs u v) j := reading A u v j
  rw [← w]
  exact Diagram.paths_same (recover q e h v j)


end Singular.Signal.Adapt
end
