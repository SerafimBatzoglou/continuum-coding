import Continuum.CompleteDescent

/-! # Simultaneous decoding, arithmetic and bottom products over the full adjustment -/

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

namespace Rows
variable [Nonempty P] [Nonempty R] {t : Rows m P}

open Fol

def key (t : Rows m P) : Index (height 1) → Value P :=
  Function.extend (triple 0) (fun z => t.Z 0 z.1 z.2.1 z.2.2) (fun _ => ⊥)

omit [Nonempty P] in
theorem key_at (t : Rows m P) (u v x) : t.key (triple 0 (u,v,x)) = t.Z 0 u v x :=
  (triple 0).injective.extend_apply _ _ _

theorem Linked.functional (h : Linked t 0) (l : i ≤ m) : SingleCell (t.Z i) := by
  rcases l.eq_or_lt with rfl|d
  · exact h.top.single
  exact (h.tables i (Nat.zero_le _) d).single

structure Decoded (t : Rows m P) : Prop where
  single : ∀ i ≤ m, SingleCell (t.Z i)
  base : ∀ u v x, t.key (triple 0 (u,v,x)) = t.Z 0 u v x
  next : ∀ i < m, ∀ u v x y,
    readValue (t.Z i) (cell (i+1) (u,v,x)) y = lit (t.Z (i+1) u v x) y
  top : ∀ j h u v x,
    readValue (t.Z m) (predicate (m+1) (j,h,u,v)) x = lit (bits (labels m) (t.B m j) h u v) x
  proper : ∀ i ≤ m, ∀ j p, Grove.Proper (bits (labels i) (t.B i j)) p
  pair : ∀ i, ∀ l : i < m, ∀ j h u v x p, Nonempty (Grove.Branch
      (bits (labels (i+1)) (t.B (i+1) (between l.le (j,h,u,v,x)))) p) ↔
      (lit (bits (labels i) (t.B i j) h u v) x).atCond p

theorem Linked.decode (h : Linked t 0) (s : AdjustedLevels P (m+1)) (cb : Jech32)
    (cp : ∀ i ≤ m, ClosurePoints (height (i+1)) P) : Decoded t := by
  refine ⟨fun _ l => h.functional l,t.key_at,?_,?_,fun i => h.proper i (Nat.zero_le _),?_⟩
  · intro i l u v x y
    obtain ⟨E,b⟩ := s.enumerations cb (show i+1 ≤ m+1 by omega)
    rw [(h.tables i (Nat.zero_le _) l).exact (height_reg i) (cp i l.le) E b,lowerBits_at]
  · intro j a u v x
    obtain ⟨E,b⟩ := s.enumerations cb le_rfl
    rw [h.top.exact (height_reg m) (cp m le_rfl) E b,topBits_at]
  intro i l j a u v x
  exact (Grove.Exact.iff_branch (labels (i+1))).mp (h.exact i (Nat.zero_le _) l j a u v x)

theorem prepare (m : ℕ) (cb : Jech32) (mc : Jech615) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P) (t : Rows m P),
      Done t 0 ∧ Decoded t ∧
      boolean_realize_sentence (_root_.V (Value P)) (powerEq 0 1) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value P)) (powerEq (m+1) (m+2)) = ⊤ ∧
      (∀ j p, ¬ Nonempty (Grove.Branch (bits (labels 0) (t.B 0 j)) p)) := by
  obtain ⟨Q,_,_,r,h⟩ := descend cb mc (Nat.zero_le m)
  have a := h.scope.levels
  refine ⟨Q,_,_,r,h,h.toLinked.decode a cb (fun i l => h.scope.points i (by omega)),
    a.gch 0 (by omega) (h.scope.power 0 (by omega)),a.gch _ le_rfl h.scope.upper,?_⟩
  rintro j p ⟨b⟩
  have inf := (h.scope.pool 0 (by omega)).reg.aleph0_le
  exact (h.cc.single inf j p).no_branch (h.trees j) inf (height_reg 0) b

end Rows

end Continuum.Preparation.Batch
end
