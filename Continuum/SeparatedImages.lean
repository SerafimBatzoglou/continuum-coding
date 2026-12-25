import Continuum.InitialImages

/-! # Simultaneous strict separation of the named address images -/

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


abbrev Books (κ μ : Cardinal.{0}) (P : Type) [Preorder P] :=
  ∀ b : Address κ μ, Index κ → Iio b.val → Value P

variable {E : Books κ μ P} {s : Set (Address κ μ)} {u : Index κ}

def includeBelow {b c : Address κ μ} (l : b < c) (x : Iio b.val) : Iio c.val :=
  ⟨x.val,lt_trans (show x.val < b.val from x.property) (show b.val < c.val from l)⟩

def SeparatedAt (E : Books κ μ P) (s : Set (Address κ μ)) (u : Index κ) (p : P) :=
  ∀ b ∈ s, ∀ c ∈ s, ∀ l : b < c,
    (imageBefore (E c) u ⟨b.val,l⟩).atCond p ∧
    ∀ x q, q ≤ p → (imageBefore (E b) u x).atCond q →
      (imageBefore (E c) u (includeBelow l x)).atCond q

abbrev Pairs (s : Set (Address κ μ)) := {x : s × s // x.1.val < x.2.val}

def requirement (E : Books κ μ P) (z : Pairs s × Bool) (u v : Index κ) (p : P) :=
  let b := z.1.val.1.val
  let c := z.1.val.2.val
  if z.2 then transport (E b) (E c) (includeBelow z.1.property) u v p
  else (E c v ⟨b.val,z.1.property⟩).atCond p

theorem separates (reg : RegularHeight κ) (cp : ClosurePoints κ P)
    (bij : ∀ b p, BijAt p (E b)) (sz : #s < κ) :
    ∃ c : Name κ P, (∀ p, ClubAt c p) ∧ ∀ u p, (c u).atCond p → SeparatedAt E s u p := by
  let D := requirement (s := s) E
  have down : ∀ b u v p q, q ≤ p → D b u v p → D b u v q := by
    rintro ⟨z,_|_⟩ u v p q l
    · exact Value.down _ l
    · exact transport_down l
  have one : ∀ b u v w p q, D b u v p → D b u w q → Compatible p q → v = w := by
    rintro ⟨z,_|_⟩ u v w p q
    · rintro m n ⟨t,l,k⟩
      exact ((bij z.val.2.val t).exactEq t le_rfl v w _ _
        (Value.down _ l m) (Value.down _ k n)).mpr rfl
    · exact transport_one (bij _) (bij _)
  have small : #(Pairs s × Bool) < κ := by
    simp only [mk_prod,lift_id]
    apply mul_lt_of_lt reg.unct.le _ (mk_lt_aleph0.trans reg.unct)
    apply (mk_subtype_le _).trans_lt
    simp only [mk_prod,lift_id]
    exact mul_lt_of_lt reg.unct.le sz sz
  obtain ⟨o⟩ := Index.nonempty reg.unct.le
  refine ⟨closureClub D o,fun p => closureClub_club cp small down one p o,?_⟩
  intro u p m b hb c hc l
  let z : Pairs s := ⟨(⟨b,hb⟩,⟨c,hc⟩),l⟩
  obtain ⟨low,h⟩ := (closureClub_at down).mp m
  constructor
  · apply (some_at ..).mpr
    intro q k
    obtain ⟨t,d,j,g⟩ := (some_at ..).mp ((bij c q).onto ⟨b.val,l⟩) q le_rfl
    exact ⟨t,d,⟨j,h (z,false) o low j t (d.trans k) g⟩,g⟩
  · intro x q k a
    exact image_moves (bij c) (fun i e j t d => h (z,true) i e j t (d.trans k)) a

end Continuum.Preparation.Batch
end
