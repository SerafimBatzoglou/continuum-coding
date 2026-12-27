import SingularLiteralLower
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

def goes (Z : Obj P) (u v : Point) := pairing Z (rank u) (rank v)

def CoversLevels (Z : Obj P) (p : P) :=
  ∀ u, ∀ q ≤ p, ∃ t ≤ q, ∃ v, (goes Z u v).atCond t

def Consistent (B : Bits 1 P) (Z : Obj P) (p : P) :=
  ∀ u v w y, ∀ q ≤ p, (goes Z u v).atCond q → (goes Z w y).atCond q →
    (B 2 v u).atCond q ∧ (u = w → v = y) ∧ (u < w → (B 1 v y).atCond q)

def toThrough (d : CoversLevels Z p) (e : Consistent B Z p) :
    FiniteHeight.Tower.Eval.Through B p where
  D u v q := q ≤ p ∧ (goes Z u v).atCond q
  below h := h.1
  dense u q l := by
    obtain ⟨t,m,v,j⟩ := d u q l
    exact ⟨t,m,v,m.trans l,j⟩
  level h := (e _ _ _ _ _ h.1 h.2 h.2).1
  unique := by
    rintro u v w q r h j ⟨t,k,l⟩
    exact (e _ _ _ _ _ (k.trans h.1) (Value.down _ k h.2) (Value.down _ l j.2)).2.1 rfl
  coherent := by
    intro u w v y q r c h j t k l
    exact (e _ _ _ _ _ (k.trans h.1) (Value.down _ k h.2) (Value.down _ l j.2)).2.2 c

def node (z : FiniteHeight.Tower.Eval.Through B p) (u v : Point) :=
  Value.close fun t => ∃ r, t ≤ r ∧ z.D u v r

omit [Nonempty P] in
theorem node_has (z : FiniteHeight.Tower.Eval.Through B p) (h : z.D U V q) :
    (node z U V).atCond q :=
  fun t l => ⟨t,le_rfl,q,l,h⟩

theorem point_modest (P : Type) [Preorder P] [Nonempty P] :
    modest (⟨fun u : Point => ground P (rank u),
      fun {_ _ _} e => rank_inj (point_value e)⟩ : Coordinates P Point) := by
  have l : base 1 ≤ K := (FiniteHeight.Tower.Syntax.first_eq.le).trans enough
  exact ⟨(mk_ord_toType _).le.trans l,fun u => Packed.ground_packed big _
    ((lt_ord.mp (rank_lt u)).le.trans l)⟩

theorem giveNodes (z : FiniteHeight.Tower.Eval.Through B p) :
    ∃ w : Candidates K P, goes w.val = node z := by
  obtain ⟨w,h⟩ := ((point_modest P).prod (point_modest P)).write (fun i => node z i.1 i.2)
  exact ⟨w,funext fun i => funext fun j => congrFun h (i,j)⟩

end Singular.Signal.Literal
end
