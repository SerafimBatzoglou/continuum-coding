import SingularDiagramGraph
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

open SmallName SmallName.Internal SingularProduct
open Singular.Wide.Param (Plateau)

def Fresh (R : Type) [Preorder R] [Nonempty R] :=
  ∀ Y : Candidates K R, ∃ x : Candidates K R, ∀ p,
    (x.val ⊆ᴮ ground R Ordinal.omega0).atCond p ∧ ((x.val ∈ᴮ Y.val)ᶜ).atCond p

variable [Nonempty R] {A : Listed K limit (book ch) R}

theorem newReals (A : Listed K limit (book ch) R) : Fresh R := by
  obtain ⟨f,d⟩ := separated A.reals
  let g := Packing.lift (Order.le_succ K)
  let C := fun i => f (g i)
  have e : Preparation.Batch.Separated C := by
    intro x y p h
    by_contra ne
    obtain ⟨r,l,n,a,b⟩ := d (g x) (g y) (g.injective.ne ne) p
    exact b r le_rfl ((h n r l).mp a)
  exact Missing.missing e (keepsCard A.regulars _)

def FullGraph (A : Listed K limit (book ch) R) :=
  (∀ X : Name K R, ∃ b : Token, Graph (see A) (rank b) X = ⊤) ∧
  (∀ b : Token, ∀ X : Name K R, ∀ r,
    (Graph (see A) (rank b) X).atCond r ↔ ∀ v, Same r (X v) (A.outputs b v))

theorem full (h : Exact (see A)) : FullGraph A := by
  refine ⟨?_,fun _ _ _ => graph_iff h⟩
  intro X
  obtain ⟨b,rfl⟩ := A.onto X
  refine ⟨b,Value.ext fun r => ⟨fun _ => trivial,fun _ => ?_⟩⟩
  exact (graph_iff h).mpr (fun _ _ _ => Iff.rfl)

theorem result (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (pow : 2 ^ K = Order.succ K) :
    ∃ (R : Type) (_ord : Preorder R) (_ne : Nonempty R),
      ∃ A : Listed K limit (book ch) R, Exact (see A) ∧ TrueHeight K R ∧ Plateau K R ∧
        Fresh R ∧ FullGraph A := by
  have l : ℵ_ 2 ≤ K := aleph_le_aleph.mpr (by
    simpa using (Ordinal.natCast_lt_omega0 2).le)
  obtain ⟨S,o,n,B,e,h,t⟩ := actual ch l pow (book ch)
  exact ⟨S,o,n,B,e,h,t,newReals B,full e⟩

end Diagram
end Singular.Signal
end
