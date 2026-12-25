import Continuum.RaisedPredecessors

/-! # Agreement of the fixed tuple term with ranks at a different cardinal -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}

variable {R S : BRel m} {r : Binary P} {I J : Type}
open SmallName.Compiled (const_and const_neg)

open Packing
open SmallName.Compiled (slot_mem points_eq agree_at)
variable {ρ η : Cardinal.{0}} {X Y : Type} {h : ρ ≤ base (m+1)} {A : Block ρ X}
    {t : Tuple.Scheme h A} {E : Block η Y}


open Continuum.FiniteHeight.Tuple (Scheme Built val)
open Reading (left_val right_val fst_val snd_val and_val or_val lex_val)
variable {Γ : Type 1} {C : Context m Γ} {v : C.Slot → Obj P}
    {f : Γ → X} {g : Γ → Continuum.Index ρ}

structure Evaluated (b : Built C t f) (v : C.Slot → Obj P) (E : Block η Y) (y : Y) (p : P) where
  box : Box P t E
  tuple : Computes b.tuple v (box.enc.point y) p
  peak : Computes b.peak v (pointAt P (E.peak y)) p

def single (h : ρ ≤ base (m+1)) (inf : ℵ₀ ≤ ρ) (size : η ≤ Order.succ (width m))
    (big : ℵ₀ ≤ η) {u : C.Term (fun γ => val h (g γ))} {i : Continuum.Index η}
    (a : Computes u v (pointAt P i) p) :
    Evaluated (Built.one h inf g u) v (coord big) i p :=
  ⟨Box.atom h inf size big,a,a⟩

theorem max_ok (i j : Continuum.Index η) (p : P) :
    (Values.maxValue (pointAt P i) (pointAt P j) (pointAt P (max i j))).atCond p := by
  rw [Values.maxValue]
  have lt : (pointAt P i ∈ᴮ pointAt P j) = Value.const P (i < j) := slot_mem i j
  rw [lt]
  rcases lt_or_ge i j with h|h
  · rw [max_eq_right h.le]
    exact left_at ⟨h,eq_refl _ _⟩
  · rw [max_eq_left h]
    exact right_at ⟨fun _ _ => h.not_gt,eq_refl _ _⟩

variable {B : Built C t f} {y : Y}

def Evaluated.cons (b : Evaluated B v E y p) {u : C.Term (fun γ => val h (g γ))}
    {i : Continuum.Index η} (a : Computes u v (pointAt P i) p) :
    Evaluated (B.cons g u) v ((coord E.inf).pair E) (i,y) p := by
  refine ⟨b.box.cons,a.pair b.tuple,?_⟩
  exact Computes.two (maximum_realizes P)
    (fun γ => (Values.maximum_realizes P).ground_unique (Values.max_test h (g γ) (A.peak (f γ))))
    a b.peak (small_index b.box.size _) (max_ok i (E.peak y) p)

theorem Evaluated.rank (b : Evaluated B v E y p) : Computes B.rank v (pointAt P (E.rank y)) p := by
  have hr := b.box.earlier.reads
  have u := Computes.two (restrict_realizes hr)
    (fun γ => (Values.restrict_realizes hr).ground_unique (Values.restriction t (f γ)))
    (b.box.power b.peak) b.tuple (b.box.small_before y) (b.box.restrict y p)
  exact Computes.typeOf hr (fun γ => t.rank_check (f γ)) u (small_index b.box.size _)
    (b.box.order y p)

end Continuum.FiniteHeight.Raised
end
