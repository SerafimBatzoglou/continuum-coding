import SingularDiagramLocate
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

theorem node_lt (x : Points 1) : rank x < K.ord :=
  (rank_lt x).trans (ord_lt_ord.mpr (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 1)))

abbrev Entry := Token × Ix K × Points 1 × Points 1 × Bool × Fin 3

def number (j : Bool) (k : Fin 3) := 2 * k.val + j.toNat

theorem number_unique {j j' : Bool} {k k' : Fin 3} (h : number j k = number j' k') :
    j = j' ∧ k = k' := by
  cases j <;> cases j' <;> simp [number] at * <;> omega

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

abbrev Trees (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) := Source ch K limit

def cell (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (u : Token) (v : Ix K) (j : Bool) :
    Bits 1 (Trees ch) :=
  relation (arith ch) (initial ch K limit (slot u (some v),j))

def onEntry (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : Entry → Value (Trees ch)
  | (u,v,x,y,j,k) => cell ch u v j k x y

def more (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : Extra (Trees ch) :=
  fun b x y z k => Function.extend place (onEntry ch) (fun _ => ⊥) (b,x,y,z,k)

theorem more_at (u : Token) (v : Ix K) (x y : Points 1) (j : Bool) (k : Fin 3) :
    more ch (rank u) (rank v) (rank x) (rank y) (number j k) = cell ch u v j k x y :=
  place.injective.extend_apply (onEntry ch) (fun _ => ⊥) (u,v,x,y,j,k)

abbrev book (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) := labels (more ch)

def decode (σ : Projection R (Board (labels D))) (F : O → Path R)
    (f : Path R) (v : Ix K) (j : Bool) : Bits 1 R :=
  fun k x y => Value.close fun r =>
    Read σ r f (F (rank v)) (F (rank x)) (F (rank y)) (number j k + 5) true

theorem decode_at (v : Ix K) (j : Bool) (k : Fin 3) (x y : Points 1) :
    (decode σ F f v j k x y).atCond r ↔
      Read σ r f (F (rank v)) (F (rank x)) (F (rank y)) (number j k + 5) true := by
  constructor
  · intro e t l
    obtain ⟨u,m,h⟩ := e t l
    obtain ⟨w,g,d⟩ := h u le_rfl
    exact ⟨w,g.trans m,d⟩
  exact fun e t l => ⟨t,le_rfl,e.down l⟩

end Diagram
end Singular.Signal
end
