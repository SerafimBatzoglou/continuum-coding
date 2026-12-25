import Continuum.DescentScope

/-! # The actual intervening orders at an arbitrary lower row of the descent -/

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

theorem power_width (l : i < n) : width n ^ width i = width n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [width,← power_mul,mul_eq_left (infinite n) (increasing.monotone (Nat.le_of_lt_succ l))
      (aleph0_pos.trans_le (infinite i)).ne']

namespace Scope

theorem lower_table [Nonempty P] (s : Scope P m k) (l : i+1 ≤ k)
    (cb : Jech32) (mc : Jech615) (D : Address θ ρ₀ → Value P) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R) (G : Ranked R P θ) (Z : Board θ R),
      G.Fuses (width i) ∧ Function.Surjective G.proj ∧ Scope R m (i+1) ∧
      G.toProjection.QuotientCC ρ₀ ∧ Records Z (fun b => pull G.toProjection (D b)) ∧
      ∀ (I : Type) (L : I → Levels P θ ρ₀), Grove.ProductCC L →
        Grove.ProductCC (fun b => moveTree G.toProjection (L b)) := by
  have h := l.trans s.cut
  obtain ⟨E,bij⟩ := s.levels.enumerations cb h
  have a : Sheet.Settings E (width i) :=
    ⟨infinite _,rfl,s.points i (by omega),s.collect i (by omega),bij⟩
  obtain ⟨B,all⟩ := s.catalog l
  obtain ⟨t⟩ := Sheet.traces (D := D) all a (height_le (i+1)) (power_width (Nat.lt_succ_self i)).le
  have f := a.fuses (D := D)
  have cc := t.quotient (s.pool _ h)
  have sz : DenseSize λ₀ (Sheet E D) := Sheet.density all (infinite _) rfl
    ((height_le _).trans (increasing.monotone (by omega)))
    ((height_le _).trans (increasing.monotone (by omega))) (power_width (by omega)) s.density
  have onto := Sheet.onto (D := D) (E := E) (height_reg i)
  have := Sheet.nonempty (E := E) (D := D) (height_reg i)
  exact ⟨_,_,_,Sheet.ranked E D,Sheet.written E D,f,onto,s.advance l f cc onto sz,
    cc,Sheet.records mc a.reg a.cp bij,fun _ _ c => t.products (s.pool _ h) c (Grove.read_lists f)⟩

theorem lower_forest (s : Scope P m k) (l : i+1 ≤ k) (size : #I ≤ λ₀) :
    let S := Grove.Stage P δ θ I
    let G := Grove.Stage.ranked P δ θ I
    G.Fuses (width i) ∧ Scope S m (i+1) ∧ G.toProjection.QuotientCC ρ₀ ∧
    (∀ (J : Type) (L : J → Levels P θ ρ₀), Grove.ProductCC L →
      Grove.ProductCC (fun b => moveTree G.toProjection (L b))) ∧
    ∃ B : I → Levels S δ θ, (∀ b, Grove.Stage.Displays b (B b)) ∧
      (∀ b, Grove.Tree (B b)) ∧ Grove.ProductCC B := by
  have h := l.trans s.cut
  have r := s.resources (Nat.le_of_succ_le l)
  have f := Grove.Stage.fuses (I := I) r (infinite i) rfl (s.collect i (by omega))
  obtain ⟨C,all⟩ := s.catalog l
  obtain ⟨t⟩ := Grove.Stage.traces (I := I) all (infinite i) (height_le i) rfl
    (height_le (i+1)) (power_width (Nat.lt_succ_self i)).le
  have cc := t.quotient (s.pool _ h)
  have den : DenseSize λ₀ (Grove.Stage P δ θ I) :=
    Grove.Stage.density all (infinite i) (height_le i) rfl
      ((height_le _).trans (increasing.monotone (by omega))) size (power_width (by omega)) s.density
  choose B disp using fun b : I => Grove.Stage.display r (height_reg i) b
  exact ⟨f,s.advance l f cc (Grove.Stage.onto (height_reg i)) den,cc,
    fun _ _ c => t.products (s.pool _ h) c (Grove.read_lists f),B,disp,
    fun b => (disp b).tree r f,Grove.Stage.full_cc r f (s.pool i (by omega)).reg
      (height_strict (Nat.lt_succ_self i)) disp⟩

end Scope

end Continuum.Preparation.Batch
end
