import SingularLiteralReport
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Literal
open Continuum Cardinal Value Set SmallName Internal Language
open Language.Matrix (add)
open Continuum.Index (rank rank_lt ofOrd rank_ofOrd rank_inj)
open BooleanTest (lit)
local notation "Ix" => Continuum.Index
local notation "H₁" => Continuum.Index ℵ₁
local notation "Mat" => Language.Matrix
variable {P : Type} [Preorder P] [Nonempty P] {α β : Type} {I : Type*} {g : α → Obj P}
    {p q : P} {a b : Ordinal.{0}} {i j : α}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Diagram Stage Address
variable {ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁} {A : Listed K limit (book ch) P}
  {c : Fin 3 → α}

variable {s k d x y L : α} {w u : Diagram.O}

variable {m z l t : α} {v : Diagram.O}

def points (P : Type) [Preorder P] [Nonempty P] (a : Diagram.O) : Coordinates P a.ToType where
  point i := ground P (Diagram.index a i).val
  apart e := (Diagram.index a).injective (Subtype.ext (point_value e))

def modest {J : Type} (C : Coordinates P J) :=
  #J ≤ K ∧ ∀ j, Packed K (C.point j)

theorem point_size (P : Type) [Preorder P] [Nonempty P] (h : a.card ≤ K) :
    modest (points P a) :=
  ⟨(mk_toType _).le.trans h,fun i => Packed.ground_packed big _
    ((Ordinal.card_le_card (show (Diagram.index a i).val < a from
      (Diagram.index a i).property).le).trans h)⟩

theorem modest.prod {J N : Type} {C : Coordinates P J} {D : Coordinates P N}
    (e : modest C) (f : modest D) : modest (C.prod D) := by
  refine ⟨?_,fun i => Packed.pair big (e.2 i.1) (f.2 i.2)⟩
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' e.1 f.1).trans_eq (mul_eq_self big)

theorem modest.write {J : Type} {C : Coordinates P J} (e : modest C) (f : J → Value P) :
    ∃ z : Candidates K P, C.trace z.val = f :=
  ⟨⟨_,C.packed_write big e.1 e.2 f⟩,C.trace_write f⟩

theorem realize_map (P : Type) [Preorder P] [Nonempty P] (h : a.card ≤ K) :
    ∃ z : Candidates K P, relate z.val (width a) a = mapping a := by
  have m : (width a).card ≤ K := (Ordinal.card_le_card (width_le a)).trans h
  obtain ⟨z,e⟩ := ((point_size P m).prod (point_size P h)).write
    (fun i => Value.const P (position a (Diagram.index (width a) i.1).val = (Diagram.index a i.2).val))
  refine ⟨z,?_⟩
  funext x y p
  apply propext
  have g (l : x < width a) (k : y < a) :
      (pairing z.val x y).atCond p ↔ position a x = y := by
    obtain ⟨i,b⟩ := (Diagram.index (width a)).surjective ⟨x,l⟩
    obtain ⟨j,c⟩ := (Diagram.index a).surjective ⟨y,k⟩
    have v : pairing z.val (Diagram.index (width a) i).val (Diagram.index a j).val =
        Value.const P (position a (Diagram.index (width a) i).val = (Diagram.index a j).val) :=
      congrFun e (i,j)
    rw [b,c] at v
    rw [v]
    rfl
  exact ⟨fun v => ⟨v.1,(g v.1 v.2.1).mp v.2.2⟩,fun v => by
    have b := v.2.symm.trans_lt (earlier v.1)
    exact ⟨v.1,b,(g v.1 b).mpr v.2⟩⟩

end Singular.Signal.Literal
end
