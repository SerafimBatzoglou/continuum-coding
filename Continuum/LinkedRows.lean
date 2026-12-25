import Continuum.BetweenRows
import Continuum.TopPredicates

/-! # Persistence of the full chain of tables and branch decisions -/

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

structure Rows (m : ℕ) (P : Type) [Preorder P] where
  Z : ∀ i, Board (height (i+1)) P
  B : ∀ i, Forest m i P

namespace Rows

def move (t : Rows m P) (π : Projection R P) : Rows m R :=
  ⟨fun i => projectBoard π (t.Z i),fun i j => moveTree π (t.B i j)⟩

def insert (t : Rows m P) (i : ℕ) (Z : Board (height (i+1)) P) (B : Forest m i P) : Rows m P :=
  ⟨Function.update t.Z i Z,Function.update t.B i B⟩

def blank (m : ℕ) (P : Type) [Preorder P] : Rows m P :=
  ⟨fun _ _ _ _ => ⊥,fun _ _ _ _ _ => ⊥⟩

variable [Nonempty P] [Nonempty R] {t : Rows m P}

structure Linked (t : Rows m P) (k : ℕ) : Prop where
  top : Records (t.Z m) (topBits m (t.B m))
  tables : ∀ i, k ≤ i → i < m → Records (t.Z i) (lowerBits i (t.Z (i+1)))
  proper : ∀ i, k ≤ i → i ≤ m → ∀ b p, Grove.Proper (bits (labels i) (t.B i b)) p
  exact : ∀ i, k ≤ i → ∀ l : i < m, ∀ b h u v x,
    Grove.Exact (t.B (i+1) (between l.le (b,h,u,v,x))) (lit (bits (labels i) (t.B i b) h u v) x)

theorem Linked.move (h : Linked t k) (s : Scope P m n) (cc : π.QuotientCC (height (k+1))) :
    Linked (t.move π) k := by
  constructor
  · simp only [Rows.move,topBits_pull]
    exact h.top.lift π
  · intro j l d
    simp only [Rows.move,lowerBits_pull]
    exact (h.tables j l d).lift π
  · intro j l d b p
    exact Grove.Proper.move π (h.proper j l d b _)
  intro j l d b a u v x
  simp only [Rows.move,Grove.bits_project,← Table.pull_lit]
  exact (h.exact j l d b a u v x).move (s.pool k (by omega)) cc (height_reg (j+1))
    (height_strict (by omega)) (s.points (j+1) (by omega)) (s.points k (by omega))



theorem Linked.insert (h : Linked t (i+1)) (l : i < m) (Z : Board θ P) (B : Forest m i P)
    (table : Records Z (lowerBits i (t.Z (i+1))))
    (pr : ∀ b p, Grove.Proper (bits (labels i) (B b)) p)
    (e : ∀ b a u v x, Grove.Exact (t.B (i+1) (between l.le (b,a,u,v,x)))
      (lit (bits (labels i) (B b) a u v) x)) : Linked (t.insert i Z B) i := by
  constructor
  · simpa only [Rows.insert,Function.update_of_ne l.ne'] using h.top
  · intro j d f
    rcases d.eq_or_lt with rfl|v
    · simpa only [Rows.insert,Function.update_self,Function.update_of_ne (Nat.succ_ne_self _)]
        using table
    simpa only [Rows.insert,Function.update_of_ne v.ne',
      Function.update_of_ne (Nat.lt_succ_of_lt v).ne'] using h.tables j v f
  · intro j d f
    rcases d.eq_or_lt with rfl|v
    · simpa only [Rows.insert,Function.update_self] using pr
    simpa only [Rows.insert,Function.update_of_ne v.ne'] using h.proper j v f
  intro j d f
  rcases d.eq_or_lt with rfl|v
  · simpa only [Rows.insert,Function.update_self,Function.update_of_ne (Nat.succ_ne_self _)] using e
  simpa only [Rows.insert,Function.update_of_ne v.ne',
    Function.update_of_ne (Nat.lt_succ_of_lt v).ne'] using h.exact j v f

end Rows

end Continuum.Preparation.Batch
end
