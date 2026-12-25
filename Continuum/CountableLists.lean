import Continuum.DescentBasis

/-! # Countable sequences of ground values through every order of the descent -/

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

def NoLists (P : Type) [Preorder P] :=
  ∀ ⦃I J : Type⦄, #I < height 1 → ∀ (X : I → J → Value P) p,
    (∀ i, (⨆ j, X i j).atCond p) → ∃ q ≤ p, ∀ i, ∃ j, (X i j).atCond q

theorem NoLists.of_closed (cl : ShortClosed (height 1) P) : NoLists P := by
  intro I J size X p tot
  exact together (height_reg 0) cl size p (fun i q => ∃ j, (X i j).atCond q)
    (fun i => (some_at ..).mp (tot i))
    (fun _ _ _ d h => h.imp fun _ m => Value.down _ d m)

theorem Iterated.no_lists (it : Iterated n P) : NoLists P := by
  obtain ⟨π,onto⟩ := it.presentation
  have cl : ShortClosed (height 1) (Forcing n) := by
    intro a f anti
    have c (j : Fin n) : ShortClosed (height 1) (Adjust (width j.val)) :=
      shorter (Order.succ_le_succ (infinite _)) (Adjust.closed (infinite _))
    choose g low using fun j => c j a (fun b => f b j) (fun _ _ e => anti e j)
    exact ⟨g,fun b j => low j b⟩
  intro I J sz X p tot
  obtain ⟨r,h⟩ := onto p
  subst p
  obtain ⟨q,l,g⟩ := NoLists.of_closed cl sz (fun i j => pull π (X i j)) r (by
    intro i
    rw [← pull_join]
    exact tot i)
  exact ⟨π.proj q,π.mono l,g⟩

theorem NoLists.lift (h : NoLists P) {G : Ranked R P (height (i+1))} (f : G.Fuses (width i)) :
    NoLists R := by
  intro I J sz X a tot
  obtain ⟨c,d,Y,u,e⟩ := Grove.read_lists f
    (sz.trans_le (height_strict.monotone (by omega))) X a tot
  obtain ⟨q,l,g⟩ := h sz Y _ u
  obtain ⟨r,k,v⟩ := G.lift _ _ l
  exact ⟨r,k.trans d,fun i => (g i).imp fun j t => e i j r k (Value.down _ v t)⟩

end Continuum.Preparation.Batch
end
