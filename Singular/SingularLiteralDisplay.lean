import SingularLiteralLocate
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

def rows (P : Type) [Preorder P] [Nonempty P] : Coordinates P H₁ where
  point i := ground P (rank i)
  apart e := rank_inj (point_value e)

theorem rows_size (P : Type) [Preorder P] [Nonempty P] : modest (rows P) :=
  ⟨(mk_ord_toType _).le.trans enough,fun i => Packed.ground_packed big _
    ((lt_ord.mp (rank_lt i)).le.trans enough)⟩

theorem nat_size (P : Type) [Preorder P] [Nonempty P] : modest (Coordinates.nat P) :=
  ⟨mk_nat.le.trans big,fun i => Packed.ground_packed big _ ((Ordinal.card_le_card
    (Ordinal.natCast_lt_omega0 i).le).trans (Ordinal.card_omega0.le.trans big))⟩

theorem list_bound (h : a.card ≤ K) :
    ∃ d : Diagram.O, K.ord ≤ d ∧ a < d ∧ d.card ≤ K := by
  have l : (a+1).card ≤ K := by
    rw [Ordinal.card_add,Ordinal.card_one]
    exact (add_le_add h (one_lt_aleph0.le.trans big)).trans_eq (add_eq_self big)
  rcases le_total K.ord (a+1) with e|e
  · exact ⟨_,e,(show a < a + 1 from Order.lt_succ a),l⟩
  exact ⟨K.ord,le_rfl,((show a < a + 1 from Order.lt_succ a)).trans_le e,(card_ord _).le⟩

def Displays (Z : Obj P) (F : Diagram.O → Path P) (a : Diagram.O) :=
  (∀ x < K.ord, listed Z x = F x) ∧ listed Z a = F a

theorem display (F : Diagram.O → Path P) (h : a.card ≤ K) :
    ∃ z : Candidates K P, Displays z.val F a := by
  obtain ⟨d,k,l,e⟩ := list_bound h
  obtain ⟨z,x⟩ := ((point_size P e).prod ((rows_size P).prod (nat_size P))).write
    (fun v => F (Diagram.index d v.1).val v.2.1 v.2.2)
  have g (b : Diagram.O) (u : b < d) : listed z.val b = F b := by
    obtain ⟨i,r⟩ := (Diagram.index d).surjective ⟨b,u⟩
    funext j n
    have t : listed z.val (Diagram.index d i).val j n = F (Diagram.index d i).val j n :=
      congrFun x (i,j,n)
    rw [r] at t
    exact t
  exact ⟨z,fun _ m => g _ (m.trans_le k),g _ l⟩

theorem Displays.meaning (A : Listed K limit (book ch) P) {Z : Obj P}
    (d : Displays Z (path (see A)) a) (ax : a.card ≤ K) (p : P) :
    Means (see A) (listed Z a) a p := by
  rw [d.2]
  exact path_exact _ (lt_ord.mpr (Order.lt_succ_iff.mpr ax)) _

theorem Displays.lower {F : Diagram.O → Path P} {Z : Obj P}
    (d : Displays Z F a) (l : b < K.ord) : Displays Z F b :=
  ⟨d.1,d.1 b l⟩

end Singular.Signal.Literal
end
