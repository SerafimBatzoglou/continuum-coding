import SingularAdaptLocate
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

theorem node_lt (x : Points 1) : rank x < top.ord :=
  (rank_lt x).trans (ord_lt_ord.mpr (show base 1 < top from by
    rw [← Grove.one_eq]
    exact (height_le 1).trans_lt (priorWidth.trans_lt room)))

abbrev Entry := Token × Ix top × Points 1 × Points 1 × Bool × Fin 3

def place : Entry ↪ O × O × O × O × ℕ where
  toFun e := (rank e.1,rank e.2.1,rank e.2.2.1,rank e.2.2.2.1,number e.2.2.2.2.1 e.2.2.2.2.2)
  inj' := by
    rintro ⟨u,v,x,y,j,k⟩ ⟨u',v',x',y',j',k'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h,g,l,m,a⟩ := h
    obtain ⟨rfl,rfl⟩ := number_unique a
    obtain rfl := rank_inj h
    obtain rfl := rank_inj g
    obtain rfl := rank_inj l
    obtain rfl := rank_inj m
    rfl


def castBits (e : ρ = base 1) (B : Grove.Bits ρ P) : Bits 1 P := by
  subst ρ
  exact B

theorem cast_pull (e : ρ = base 1) (B : Grove.Bits ρ P) (π : Projection R P)
    (k : Fin 3) (x y : Points 1) :
    castBits e (fun n u v => pull π (B n u v)) k x y = pull π (castBits e B k x y) := by
  subst ρ
  rfl

theorem cast_paths (e : ρ = base 1) (B : Grove.Bits ρ P) :
    Nonempty (FiniteHeight.Tower.Eval.Through (castBits e B) p) ↔ Nonempty (Grove.Branch B p) := by
  subst ρ
  exact Grove.Branch.original.symm

def cell (u : Token) (v : Ix top) (j : Bool) : Bits 1 Ground :=
  castBits Grove.one_eq (relation top (slot u (some v),j))

def onEntry : Entry → Value Ground
  | (u,v,x,y,j,k) => cell u v j k x y

def more : Extra Ground :=
  fun b x y z k => Function.extend place onEntry (fun _ => ⊥) (b,x,y,z,k)

theorem more_at (u : Token) (v : Ix top) (x y : Points 1) (j : Bool) (k : Fin 3) :
    more (rank u) (rank v) (rank x) (rank y) (number j k) = cell u v j k x y :=
  place.injective.extend_apply onEntry (fun _ => ⊥) (u,v,x,y,j,k)

abbrev book := panel more

def decode (σ : Projection R (Board (panel D))) (F : O → Path R)
    (f : Path R) (v : Ix top) (j : Bool) : Bits 1 R :=
  fun k x y => Value.close fun r =>
    Read σ r f (F (rank v)) (F (rank x)) (F (rank y)) (number j k + 5) true

theorem decode_at (v : Ix top) (j : Bool) (k : Fin 3) (x y : Points 1) :
    (decode σ F f v j k x y).atCond r ↔
      Read σ r f (F (rank v)) (F (rank x)) (F (rank y)) (number j k + 5) true := by
  constructor
  · intro e t l
    obtain ⟨u,m,h⟩ := e t l
    obtain ⟨w,g,d⟩ := h u le_rfl
    exact ⟨w,g.trans m,d⟩
  exact fun e t l => ⟨t,le_rfl,e.down l⟩


end Singular.Signal.Adapt
end
