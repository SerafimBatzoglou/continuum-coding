import SingularDiagramTree
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

namespace Diagram

variable {a b d x y : O} {s : R}

open Continuum.Index (rank ofOrd rank_lt rank_ofOrd rank_inj)
open BooleanTest (lit)

variable {D : Extra P} {σ : Projection R (Board (labels D))} {f g h i : Path R} {z : O}

variable {F : O → Path R} {M : O → O → R → Prop}

open Stage Preparation BooleanTest
open FiniteHeight (base Points)
open FiniteHeight.Tower.Eval (Bits)
open Iteration.Blocks (slot)
variable {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁}

open Iteration.Final (Same)
variable {δ : Projection R (Board (book ch))} {u : Token} {v : Ix K} {j : Bool}

def lifted (δ : Projection R (Board (book ch))) (u : Token) (v : Ix K) (j : Bool) :
    Bits 1 R :=
  relation (arith ch) (pullTrees δ
    (pullTrees (Board.head (book ch)) (initial ch K limit)) (slot u (some v),j))

theorem lifted_at (k : Fin 3) (x y : Points 1) :
    (lifted δ u v j k x y).atCond r ↔ (cell ch u v j k x y).atCond (δ.proj r).base := by
  unfold lifted pullTrees
  rw [relation_lift,relation_lift]
  rfl

theorem recover (q : Exact δ) (e : ListAt δ F r) (g : Means δ f (rank u) r)
    (v : Ix K) (j : Bool) (k : Fin 3) (x y : Points 1) :
    Same r (decode δ F f v j k x y) (lifted δ u v j k x y) := by
  intro t l
  rw [decode_at,lifted_at,read_iff q (g.down l)
    ((e.all q (rank_lt v)).down l) ((e.all q (node_lt x)).down l)
    ((e.all q (node_lt y)).down l)]
  change (more ch (rank u) (rank v) (rank x) (rank y) (number j k)).atCond (δ.proj t).base ↔ _
  rw [more_at]

theorem paths_same {B C : Bits 1 R} (e : ∀ k x y, Same r (B k x y) (C k x y)) :
    Same r (pathValue B) (pathValue C) := by
  intro s l
  constructor
  · intro h t k
    obtain ⟨w,m,⟨a⟩⟩ := h _ k
    exact ⟨w,m,⟨changeTree (fun i x y z j => e i x y z (j.trans (m.trans (k.trans l)))) a⟩⟩
  intro h t k
  obtain ⟨w,m,⟨a⟩⟩ := h _ k
  exact ⟨w,m,⟨changeTree (fun i x y z j => (e i x y z (j.trans (m.trans (k.trans l)))).symm) a⟩⟩

variable [Nonempty R] {A : Listed K limit (book ch) R}

theorem side_iff (q : Exact (see A)) (e : ListAt (see A) F r)
    (g : Locates (see A) F f (rank u) r) (v : Ix K) (j : Bool) :
    Same r (pathValue (decode (see A) F f v j)) (lit (A.outputs u v) j) := by
  have h := e.find q (rank_lt u) g
  have w : pathValue (lifted (see A) u v j) = lit (A.outputs u v) j := A.paths u v j
  rw [← w]
  exact paths_same (recover q e h v j)

end Diagram
end Singular.Signal
end
