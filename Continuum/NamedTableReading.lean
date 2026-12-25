import Continuum.LocalEnumerations

/-! # Reading a table with arbitrary new local enumerations and clubs -/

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


abbrev Board (κ : Cardinal.{0}) (P : Type) [Preorder P] :=
  Index κ → Index κ → Bool → Value P

variable [Nonempty P] {Z : Board κ P} {x y : Bool} {b : Address κ μ}


def SingleCell (Z : Board κ P) :=
  ∀ i j a b p, (Z i j a).atCond p → (Z i j b).atCond p → a = b

def ReadAt (Z : Board κ P) (b : Address κ μ) (x : Bool) (p : P) :=
  ∃ (E : Index κ → Iio b.val → Value P) (c : Name κ P), BijAt p E ∧ ClubAt c p ∧
    ∀ i q, q ≤ p → (c i).atCond q → (⨆ j, column E i j ⊓ Z i j x).atCond q

omit [Nonempty P] in
theorem meet_three (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    {c d e : Name κ P} (f : ClubAt c p) (g : ClubAt d p) (h : ClubAt e p) :
    ∃ q ≤ p, ∃ i, (c i).atCond q ∧ (d i).atCond q ∧ (e i).atCond q := by
  let a : Option Bool → Name κ P := fun z => z.elim c (fun b => if b then d else e)
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  obtain ⟨q,l,i,t,u⟩ := cp (Option Bool) (mk_lt_aleph0.trans reg.unct)
    (fun z => nextHit (a z)) (fun z => hit_unique (a z)) p o
  exact ⟨q,l,i,closed_hit reg f l t (u none),closed_hit reg g l t (u (some true)),
    closed_hit reg h l t (u (some false))⟩

theorem ReadAt.unique (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (E : Index κ → Iio b.val → Value P) (bij : ∀ t, BijAt t E)
    (single : SingleCell Z) (a : ReadAt Z b x p) (d : ReadAt Z b y p) : x = y := by
  obtain ⟨F,c,f,g,r⟩ := a
  obtain ⟨H,k,h,j,s⟩ := d
  obtain ⟨m,club,eq⟩ := enumerations_agree reg cp _ _ (completed f bij) (completed h bij)
  obtain ⟨q,l,i,u,v,w⟩ := meet_three reg cp g j (club p)
  obtain ⟨t,o,z,yz,vz⟩ := (some_at ..).mp (r i q l u) q le_rfl
  obtain ⟨t',a,z',yz',vz'⟩ := (some_at ..).mp (s i q l v) t o
  have e := a.trans o
  have b' := e.trans l
  have eq' : z = z' := column_agree (completed f bij) (completed h bij)
    (eq i _ (Value.down _ e w)) (complete_column E b' (Value.down _ a yz)) (complete_column E b' yz')
  subst z'
  exact single i z _ _ t' (Value.down _ a vz) vz'

theorem ReadAt.down (h : ReadAt Z b x p) (l : q ≤ p) : ReadAt Z b x q := by
  obtain ⟨E,c,e,f,r⟩ := h
  exact ⟨E,c,⟨fun i => Value.down _ l (e.total i),fun i => Value.down _ l (e.onto i),
    fun t d => e.exactEq t (d.trans l)⟩,f.down l,fun i t d => r i t (d.trans l)⟩

end Continuum.Preparation.Batch
end
