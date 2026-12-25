import Continuum.BranchDensity

/-! # Preserving the descending arithmetic through branch selection -/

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

theorem Scope.pick (s : Scope P m k) (l : i+1 ≤ k) (sz : #I ≤ λ₀)
    {L : I → Levels P (height (i+1)) (height (i+2))}
    (tr : ∀ b, Tree (L b)) (cc : ProductCC L) (C : I → Value P) :
    let G := Sprout.ranked L C
    Function.Surjective G.proj ∧ G.Fuses (width i) ∧ Scope (Sprout L C) m (i+1) ∧
    G.toProjection.QuotientCC ρ₀ ∧ Sprout.UnusedCC L C ∧
    (∀ b, Tree (moveTree G.toProjection (L b))) ∧
    (∀ b a, Nonempty (Grove.Branch (bits (labels (i+1))
      (moveTree G.toProjection (L b))) a) ↔ (C b).atCond a.first) ∧
    (∀ (J : Type) (B : J → Levels P δ θ), ProductCC B →
      ProductCC (fun b => moveTree G.toProjection (B b))) := by
  have h := l.trans s.cut
  obtain ⟨onto,c,_,u,t,b⟩ := Sprout.selection (fun j e => s.pool j (e.trans h)) tr cc C
  have f := Sprout.fuses (C := C) tr (height_reg _) (height_strict (Nat.lt_succ_self _))
    (infinite i) rfl (s.collect i (by omega))
  have size : #(Index (width (m+1))) ≤ width (m+1) := (mk_ord_toType _).le
  obtain ⟨B,all⟩ := s.upper_matrices size size
  have d : DenseSize λ₀ (Sprout L C) :=
    Sprout.density (B := B) all (infinite _)
      ((height_le _).trans (increasing.monotone h))
      (Order.succ_le_succ (increasing.monotone h))
      (height_le (m+2)) (height_le (m+2)) sz (power_width (Nat.lt_succ_self _)) s.density
  exact ⟨onto,f,s.advance l f c onto d,c,u,t,b,fun _ _ y =>
    y.lift (height_strict (Nat.lt_succ_self _)) f⟩

end Continuum.Preparation.Batch
end
