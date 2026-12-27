import SingularDiagramRecover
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

open StationaryName (Name)
variable {X : Name K R}

def Accepts (δ : Projection R (Board (book ch))) (F : O → Path R) (f : Path R)
    (a : O) (X : Name K R) (r : R) :=
  ListAt δ F r ∧ Locates δ F f a r ∧
    ∀ v j, ∀ s ≤ r, (lit (X v) j).atCond s → (pathValue (decode δ F f v j)).atCond s

def Graph (δ : Projection R (Board (book ch))) (a : O) (X : Name K R) : Value R :=
  Value.close fun r => ∃ F f, Accepts δ F f a X r

theorem eq_of_sides {x y : Value R}
    (e : ∀ j, ∀ t ≤ r, (lit x j).atCond t → (lit y j).atCond t) : Same r x y := by
  intro s k
  refine ⟨e true s k,fun g => ?_⟩
  apply x.regular
  intro t m
  by_contra! h
  have n : (lit x false).atCond t := fun u l => h u l
  exact e false t (m.trans k) n t le_rfl (y.down m g)

theorem side_congr {x y : Value R} (e : Same r x y) (j : Bool) (l : s ≤ r)
    (m : (lit x j).atCond s) : (lit y j).atCond s := by
  cases j with
  | true => exact (e s l).mp m
  | false => exact fun t k z => m t k ((e t (k.trans l)).mpr z)

variable [Nonempty R] {A : Listed K limit (book ch) R}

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

end Diagram
end Singular.Signal
end
