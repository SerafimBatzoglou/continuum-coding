import Continuum.InstallRow

/-! # The entire finite descent over the preliminary adjustments -/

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

def Reaches (m i : ℕ) :=
  ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P) (t : Rows m P), Done t i

theorem start (it : Iterated (m+2) P) (cb : Jech32) (mc : Jech615) : Reaches m m := by
  obtain ⟨L,R,ord,ne,G,Z,_,f,onto,sz,c,_,cp,_,cc,_,_,_,_,tr,pr,d,_⟩ := it.predicates cb mc
  let B : Forest m m R := fun b => moveTree G.toProjection (L b)
  let u := (blank m R).insert m Z B
  refine ⟨R,ord,ne,u,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,Scope.top it f onto sz c cp,fun l => by omega,?_⟩
  · simpa only [u,insert,Function.update_self] using d
  · intro j l h
    omega
  · intro j l h
    obtain rfl := l.antisymm h
    simpa only [u,insert,Function.update_self] using pr
  · intro j l h
    omega
  · simpa only [u,insert,Function.update_self] using tr
  · simpa only [u,insert,Function.update_self] using cc
  intro l
  omega

theorem descend (cb : Jech32) (mc : Jech615) (l : i ≤ m) : Reaches m i := by
  obtain ⟨Q,ord,ne,it,_⟩ := iteration (m+2)
  have top := start it cb mc
  suffices ∀ k i, i+k = m → Reaches m i from this (m-i) i (by omega)
  intro k
  induction k with
  | zero =>
    intro i e
    rw [show i = m by omega]
    exact top
  | succ k ih =>
    intro j e
    obtain ⟨R,_,_,r,h⟩ := ih (j+1) (by omega)
    exact h.descend cb mc

end Rows

end Continuum.Preparation.Batch
end
