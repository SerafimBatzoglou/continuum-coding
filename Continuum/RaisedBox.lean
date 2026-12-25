import Continuum.RaisedCubes

/-! # Simultaneous evaluation of tuple boxes and all four comparisons -/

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

structure Box (P : Type) [Preorder P] [Nonempty P] (t : Scheme h A) (E : Block η Y) where
  size : η ≤ Order.succ (width m)
  enc : Coordinates P Y
  small : ∀ y, Packed (width m) (enc.point y)
  power : ∀ {Γ : Type 1} {C : Context m Γ} {v : C.Slot → Obj P} {p : P}
    {g : Γ → Continuum.Index ρ} {u : C.Term (fun γ => val h (g γ))} {i : Continuum.Index η},
    Computes u v (pointAt P i) p → Computes (t.power g u) v (cube E enc i) p
  lex : Reading P t.lex
  left : Reading P t.left
  right : Reading P t.right
  both : Reading P t.both
  lex_ok : ∀ x y, lex.val (enc.point x) (enc.point y) = Value.const P (E.lex x y)
  left_ok : ∀ x i, left.val (enc.point x) (pointAt P i) = Value.const P (E.peak x < i)
  right_ok : ∀ i x, right.val (pointAt P i) (enc.point x) = Value.const P (i < E.peak x)
  both_ok : ∀ x y, both.val (enc.point x) (enc.point y) = Value.const P (E.peak x < E.peak y)

def Box.atom (h : ρ ≤ base (m+1)) (inf : ℵ₀ ≤ ρ) (size : η ≤ Order.succ (width m))
    (big : ℵ₀ ≤ η) : Box P (Tuple.atom h inf) (coord big) := by
  refine ⟨size,Coordinates.ord P η.ord,small_index size,?_,
    Reading.lt,Reading.lt,Reading.lt,Reading.lt,slot_mem,slot_mem,slot_mem,slot_mem⟩
  intro Γ C v p g u i r
  rw [at_rank] at r
  have sz : (Order.succ (Continuum.Index.rank i)).card ≤ width m := by
    rw [Order.succ_eq_add_one,Ordinal.card_add,Ordinal.card_one]
    exact (add_le_add_left (size_rank size i) 1).trans_eq (Cardinal.add_one_eq (infinite m))
  exact (r.successor sz (b := fun γ => Tuple.closed h (g γ))
    (fun _ _ => Context.Term.ord_succ _)).replace
    (small_cube size _ _ (small_index size) i) (cube_atom big i p)

theorem lt_point (i j : Continuum.Index η) :
    (Reading.lt (P := P) (m := m)).val (pointAt P i) (pointAt P j) = Value.const P (i < j) :=
  slot_mem i j

theorem point_eq (i j : Continuum.Index η) :
    (pointAt P i =ᴮ pointAt P j) = Value.const P (i = j) :=
  SmallName.Compiled.slot_eq i j

def Box.cons (s : Box P t E) : Box P t.cons ((coord E.inf).pair E) := by
  let D := (coord E.inf).pair E
  let U := Coordinates.ord P η.ord
  have sm (y : Continuum.Index η × Y) : Packed (width m) ((U.prod s.enc).point y) :=
    Packed.pair (infinite m) (small_index s.size y.1) (s.small y.2)
  refine ⟨s.size,U.prod s.enc,sm,?_,Reading.lt.lex s.lex,Reading.lt.left.and s.left.right,
    Reading.lt.fst.or s.right.snd,
    (Reading.lt.left.fst.or s.right.left.snd).and (s.left.right.fst.or s.both.right.snd),
    ?_,?_,?_,?_⟩
  · intro Γ C v p g u i a
    exact Computes.two (product_realizes P)
      (fun γ => (Values.product_realizes P).ground_unique (Values.cube_product t (g γ)))
      ((Box.atom h A.inf s.size E.inf).power a) (s.power a)
      (small_cube s.size D _ sm i) (cube_pair E s.enc i p)
  · rintro ⟨i,x⟩ ⟨j,y⟩
    change _root_.Eq ((Reading.lt.lex s.lex).val (bSet.pair (pointAt P i) (s.enc.point x))
      (bSet.pair (pointAt P j) (s.enc.point y))) (Value.const P (Prod.Lex (· < ·) E.lex (i,x) (j,y)))
    rw [lex_val,lt_point,point_eq,s.lex_ok,const_and,const_or,Prod.lex_def]
  · rintro ⟨i,x⟩ j
    change _root_.Eq ((Reading.lt.left.and s.left.right).val
      (bSet.pair (pointAt P i) (s.enc.point x)) (pointAt P j)) (Value.const P (max i (E.peak x) < j))
    rw [and_val,left_val,right_val,lt_point,s.left_ok,const_and,max_lt_iff]
  · rintro i ⟨j,y⟩
    change _root_.Eq ((Reading.lt.fst.or s.right.snd).val (pointAt P i)
      (bSet.pair (pointAt P j) (s.enc.point y))) (Value.const P (i < max j (E.peak y)))
    rw [or_val,fst_val,snd_val,lt_point,s.right_ok,const_or,lt_max_iff]
  · rintro ⟨i,x⟩ ⟨j,y⟩
    change _ = Value.const P (max i (E.peak x) < max j (E.peak y))
    have pts (a : Continuum.Index η × Y) :
        (U.prod s.enc).point a = bSet.pair (pointAt P a.1) (s.enc.point a.2) := rfl
    rw [max_lt_iff]
    simp only [pts,and_val,or_val,fst_val,snd_val,left_val,right_val,lt_point,s.right_ok,
      s.left_ok,s.both_ok,const_or,const_and,lt_max_iff]

end Continuum.FiniteHeight.Raised
end
