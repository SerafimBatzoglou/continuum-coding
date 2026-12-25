import Continuum.NamedTableReading
import Continuum.TableProjection

/-! # Exact decoding after a projection with closure points -/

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
variable {a : I} {b : J}


open FiniteHeight.Values (Jech615 RealizesRelation FoundedAt ExtensionalAt downSequence)
variable {E : Index κ → I → Value P} {u v w : Index κ}


variable [Nonempty P] {Z : Board κ P} {x y : Bool} {b : Address κ μ}


def projectBoard (π : Projection R P) (Z : Board κ P) : Board κ R :=
  fun i j z => pull π (Z i j z)

theorem ReadAt.lift [Nonempty R] (π : Projection R P) (h : ReadAt Z b x (π.proj r)) :
    ReadAt (projectBoard π Z) b x r := by
  obtain ⟨E,c,e,f,g⟩ := h
  refine ⟨moveEnum π E,_,e.lift π,Table.lift_club π f,?_⟩
  intro i s l m
  apply (some_at ..).mpr
  intro t d
  obtain ⟨p,k,j,u,v⟩ := (some_at ..).mp (g i _ (π.mono l) m) _ (π.mono d)
  obtain ⟨w,a,h⟩ := π.lift _ _ k
  exact ⟨w,a,j,column_pull π E i j w (Value.down (column E i j) h u),Value.down (Z i j x) h v⟩

def readValue (Z : Board κ P) (b : Address κ μ) (x : Bool) :=
  Value.close (ReadAt Z b x)

structure Records (Z : Board κ P) (d : Address κ μ → Value P) : Prop where
  single : SingleCell Z
  positive : ∀ b x, lit (d b) x ≤ readValue Z b x

variable {d : Address κ μ → Value P}

theorem Records.lift [Nonempty R] (h : Records Z d) (π : Projection R P) :
    Records (projectBoard π Z) (fun j => pull π (d j)) := by
  refine ⟨fun i j x y r => h.single i j x y (π.proj r),?_⟩
  intro i x
  rw [← Table.pull_lit]
  intro r a s l
  obtain ⟨p,k,m⟩ := h.positive i x _ a _ (π.mono l)
  obtain ⟨t,g,e⟩ := π.lift _ _ k
  exact ⟨t,g,(m.down e).lift π⟩

theorem Records.exact (h : Records Z d) (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (E : Books κ μ P) (bij : ∀ b p, BijAt p (E b)) (b : Address κ μ) (x : Bool) :
    readValue Z b x = lit (d b) x := by
  apply le_antisymm _ (h.positive _ _)
  intro p m
  apply Value.regular
  intro q l
  obtain ⟨r,k,a⟩ := m q l
  have dec : ∃ s ≤ r, ∃ y, (lit (d b) y).atCond s := by
    obtain ⟨s,d,e|e⟩ := (d b).casesAt r
    · exact ⟨s,d,true,e⟩
    · exact ⟨s,d,false,e⟩
  obtain ⟨s,t,y,g⟩ := dec
  obtain ⟨u,v,z⟩ := h.positive _ _ s g s le_rfl
  have eq := ReadAt.unique reg cp (E b) (bij b) h.single (a.down (v.trans t)) z
  exact ⟨s,t.trans k,eq.symm ▸ g⟩

theorem AdjustedLevels.exact_after [Nonempty R] (a : AdjustedLevels P n)
    (cb : FiniteHeight.Values.Jech32) (l : i+1 ≤ n)
    {Z : Board (height (i+1)) P} {d : Address (height (i+1)) (height (i+2)) → Value P}
    (h : Records Z d) (π : Projection R P) (cp : ClosurePoints (height (i+1)) R)
    (b : Address (height (i+1)) (height (i+2))) (x : Bool) :
    readValue (projectBoard π Z) b x = lit (pull π (d b)) x := by
  obtain ⟨E,bij⟩ := a.enumerations cb l
  exact (h.lift π).exact (height_reg i) cp (fun b => moveEnum π (E b))
    (fun b _ => (bij b _).lift π) b x

end Continuum.Preparation.Batch
end
