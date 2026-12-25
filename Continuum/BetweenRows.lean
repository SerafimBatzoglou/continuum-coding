import Continuum.BranchTruth

/-! # The table graph and opposite branch addresses in the adjusted hierarchy -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}


open Set

open Fol TableOrder
open Grove (Levels bits moveTree)
open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
variable {m : ℕ}

variable {k : ℕ}

open Iteration.Prescribe (compose_cc)

local notation "δ" => height i
local notation "θ" => height (i+1)
local notation "ρ₀" => height (i+2)
local notation "μ₀" => height (m+2)
local notation "λ₀" => width (m+2)

open Grove (Tree Sprout ProductCC)

open Function.Embedding

abbrev Forest (m i : ℕ) (P : Type) [Preorder P] :=
  Index (height (m+2)) → Levels P (height i) (height (i+1))

def triple (i : ℕ) : Index (height (i+1)) × Index (height (i+1)) × Bool ↪ Index (height (i+1)) :=
  let A := Packing.coord (height_reg i).unct.le
  (prodMap (Function.Embedding.refl _) (prodMap (Function.Embedding.refl _)
    (Packing.bit (height_reg i).unct.le))).trans (A.pair (A.pair A)).rank

def cell (i : ℕ) : Index (height (i+1)) × Index (height (i+1)) × Bool ↪
    Address (height i) (height (i+1)) :=
  (triple i).trans (shift i)

def between (h : i ≤ m) : Index μ₀ × Fin 3 × Index θ × Index θ × Bool ↪ Index μ₀ :=
  let A := Packing.coord (height_reg (m+1)).unct.le
  let f := Packing.lift (height_strict.monotone (Nat.succ_le_succ (h.trans (Nat.le_succ _))))
  let g := prodMap (Function.Embedding.refl (Index μ₀))
    (prodMap (Packing.three (height_reg (m+1)).unct.le)
      (prodMap f (prodMap f (Packing.bit (height_reg (m+1)).unct.le))))
  g.trans (((A.pair (A.pair (A.pair (A.pair A)))).rank.trans
    (shift (m+1))).trans (subtype _))

def lowerBits (i : ℕ) (Y : Board (height (i+2)) P) :
    Address (height (i+1)) (height (i+2)) → Value P :=
  Function.extend (cell (i+1)) (fun z => Y z.1 z.2.1 z.2.2) (fun _ => ⊥)

theorem lowerBits_at (Y : Board ρ₀ P) (u v x) :
    lowerBits i Y (cell (i+1) (u,v,x)) = Y u v x :=
  (cell (i+1)).injective.extend_apply _ _ _

theorem lowerBits_pull (π : Projection R P) (Y : Board ρ₀ P) :
    lowerBits i (projectBoard π Y) = fun b => pull π (lowerBits i Y b) := by
  funext b
  by_cases h : ∃ t, cell (i+1) t = b
  · obtain ⟨⟨u,v,x⟩,rfl⟩ := h
    rw [lowerBits_at,lowerBits_at]
    rfl
  simp only [lowerBits,Function.extend_apply' _ _ _ h]
  exact Value.ext fun _ => Iff.rfl

def chosen (h : i ≤ m) (B : Forest m i P) : Index μ₀ → Value P :=
  Function.extend (between h)
    (fun z => lit (bits (labels i) (B z.1) z.2.1 z.2.2.1 z.2.2.2.1) z.2.2.2.2) (fun _ => ⊥)

theorem chosen_at (h : i ≤ m) (B : Forest m i P) (j k u v x) :
    chosen h B (between h (j,k,u,v,x)) = lit (bits (labels i) (B j) k u v) x :=
  (between h).injective.extend_apply _ _ _

end Continuum.Preparation.Batch
end
