import SingularLiteralPaths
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

open FiniteHeight (Points base)
open FiniteHeight.Tower.Eval (Bits Through)
open Preparation (pathValue)
local notation "Point" => Points 1
variable {B : Bits 1 P} {Z : Obj P} {U V W Y : Point} {b₀ : Bool} {i₀ : Ix K}

def request (c : Fin 3 → α) (L x d y z : α) (j : Bool) (r : Fin 3) :=
  readM c L x d y z (Diagram.number j r + 5) true

abbrev bits (A : Listed K limit (book ch) P) (L : Obj P) (a : Diagram.O) (i : Ix K) (j : Bool) :=
  decode (see A) (listed L) (listed L a) i j

theorem requested (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hd : g d = ground P (rank i₀))
    (hy : g y = ground P (rank U)) (hz : g z = ground P (rank V)) (j : Bool) (r : Fin 3) :
    (eval g (request c L x d y z j r)).atCond p ↔
      (bits A (g L) a i₀ j r U V).atCond p := by
  rw [request,read_value A h hx hd hy hz,bits,decode_at]

def pairM (c : Fin 3 → α) (L x d m y z l t : α) (j : Bool) :=
  let atHt := request c L x d z y j 2
  let same := implies (.eq y l) (Literal.test (.eq z t))
  let diff := implies (.mem y l) (request c L x d z t j 1)
  implies (Language.Matrix.link m y z) (implies (Language.Matrix.link m l t)
    (atHt.and (same.and diff)))

theorem pair_value (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hd : g d = ground P (rank i₀)) (hy : g y = ground P (rank U))
    (hz : g z = ground P (rank V)) (hl : g l = ground P (rank W))
    (ht : g t = ground P (rank Y)) (j : Bool) :
    (eval g (pairM c L x d m y z l t j)).atCond p ↔
    ∀ q ≤ p, (goes (g m) U V).atCond q → (goes (g m) W Y).atCond q →
      (bits A (g L) a i₀ j 2 V U).atCond q ∧ (U = W → V = Y) ∧
      (U < W → (bits A (g L) a i₀ j 1 V Y).atCond q) := by
  rw [pairM,imp_eq,imp_eq,imp,imp,two_imp,truth_link,truth_link,hy,hz,hl,ht]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  rw [and_eq,inf_at,requested A h hx hd hz hy,and_eq,inf_at,imp_eq,imp_eq,imp,imp,
    guarded _ _ _ (eq_test hy hl),guarded _ _ _ (natural_test hy hl),test_eq,eq_test hz ht,
    requested A h hx hd hz ht,Continuum.Index.rank_lt_rank,rank_inj.eq_iff,rank_inj.eq_iff]

end Singular.Signal.Literal
end
