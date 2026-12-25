import Continuum.AdjustedReplies

/-! # The omission game with the adjusted vertex set and certificate size -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Adjusted.Game
open Cardinal Value SmallName SmallName.Internal BooleanTest
open Preparation.Batch (width height infinite height_le FunctionAt)
open Preparation.Batch.Arrays (Domain edgesAt)
open Preparation.Batch.Arrays.Eval (coloring coloring_at avoids embedding ordinalTest)
open BooleanTest.Eval (active edge injection_at orderName)
open BooleanTest.Game (Positions Replies Play Clear left_at right_at pick_at)

abbrev vertices (P : Type) [Preorder P] [Nonempty P] := Coordinates.ord P (height 2).ord

variable {P : Type} [Preorder P] [Nonempty P] {p q : P}
    {t : ℕ → Value P} {L : Domain → Domain → Domain → Value P} {c : Domain → Mu → Value P}

abbrev Bag (P : Type) [Preorder P] [Nonempty P] := Candidates (width 2) P
abbrev vtx (a : Domain) := below P _ a
abbrev hue (v : Mu) := below P _ v

def has (F : Obj P) (i : ℕ) (a : Domain) := bSet.pair (ground P i) (vtx a) ∈ᴮ F

def blank (F : Obj P) := ⨅ i, ⨅ a, (has F i a)ᶜ

def submove (F : Obj P) (i : ℕ) (a : Domain) (G : Obj P) :=
  ⨅ j, ⨅ b, (has G j b)ᶜ ⊔ (has F j b ⊔ Value.const P (j = i ∧ b = a))

def link (S F x : Obj P) := bSet.pair F x ∈ᴮ S

def conflict (c : Domain → Mu → Value P) (F : Obj P) :=
  ⨆ i, ⨆ j, ⨆ a, ⨆ b, has F i a ⊓ (has F j b ⊓
    (Value.const P (i ≠ j ∧ a = b) ⊔ ⨆ v, c a v ⊓ (c b v)ᶜ))

def failure (t : ℕ → Value P) (L : Domain → Domain → Domain → Value P) (F : Obj P) :=
  ⨆ i, ⨆ j, ⨆ k, ⨆ a, ⨆ b, ⨆ d, has F i a ⊓ (has F j b ⊓
    (has F k d ⊓ (edge t i j k ⊓ (L a b d)ᶜ)))

def answer (S F x : Obj P) (i : ℕ) (a : Domain) :=
  ⨆ G : Bag P, ⨆ y : Bag P, link S G.val y.val ⊓
    (y.val ∈ᴮ x ⊓ submove F i a G.val)

def step (t : ℕ → Value P) (S F x : Obj P) :=
  ⨆ i, active t i ⊓ ⨅ a, answer S F x i a

variable (t L c)

def move (S F x : Obj P) :=
  conflict c F ⊔ (failure t L F ⊔ step t S F x)

def legal (S z : Obj P) :=
  ⨆ F : Bag P, ⨆ x : Bag P, z =ᴮ bSet.pair F.val x.val ⊓ move t L c S F.val x.val

def moves (S : Obj P) :=
  ⨅ z : Obj P, (z ∈ᴮ S)ᶜ ⊔ legal t L c S z

def begins (S : Obj P) :=
  ⨆ F : Bag P, ⨆ x : Bag P, link S F.val x.val ⊓ blank F.val

def witness : Value P :=
  ⨆ S : Bag P, begins S.val ⊓ moves t L c S.val

variable {t L c}

def position (P : Type) [Preorder P] [Nonempty P] (s : Pos) : Obj P :=
  ((Coordinates.nat P).prod (vertices P)).write (fun z => Value.const P (z ∈ s))

theorem position_eq (s : Pos) (i : ℕ) (a : Domain) :
    has (position P s) i a = Value.const P ((i,a) ∈ s) :=
  congrFun (Coordinates.trace_write ((Coordinates.nat P).prod (vertices P))
    (fun z => Value.const P (z ∈ s))) (i,a)

theorem small_position (P : Type) [Preorder P] [Nonempty P] (s : Pos) :
    Packed (width 2) (position P s) := by
  have inf := infinite 2
  apply Coordinates.packed_write inf
  · rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat,mk_ord_toType]
    exact (mul_le_mul' inf (height_le 2)).trans_eq (mul_eq_self inf)
  · intro i
    apply Packed.pair inf
    · exact Packed.ground_packed inf _ ((Ordinal.card_le_card
        (Ordinal.natCast_lt_omega0 i.1).le).trans (Ordinal.card_omega0.le.trans inf))
    · exact Packed.ground_packed inf _ ((Ordinal.card_le_card i.2.toOrd.property.le).trans
        ((card_ord _).le.trans (height_le 2)))

def refutes (t : ℕ → Value P) (L : Domain → Domain → Domain → Value P)
    (c : Domain → Mu → Value P) (s : Pos) (p : P) :=
  ∃ S x : Bag P, (link S.val (position P s) x.val).atCond p ∧ (moves t L c S.val).atCond p

end Continuum.Adjusted.Game
end
