import SingularLiteralOutput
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

open Iteration.Final (Same)
variable {r : Token}

def verify (c : Fin 3 → α) (s k L x y : α) :=
  (low c s k L).and ((locateM c s k L x).and (output c k L x y))

def graph (c : Fin 3 → α) (s k x y : α) : Existential α :=
  .ex (verify (some ∘ c) (some s) (some k) none (some x) (some y))

theorem less (r : Token) : (rank r).card ≤ K :=
  Order.lt_succ_iff.mp (lt_ord.mp (rank_lt r))

theorem sound (A : Listed K limit (book ch) P) (e : Params g c s k)
    (hx : g x = ground P (rank r)) (h : (eval g (verify c s k L x y)).atCond p) :
    Accepts (see A) (listed (g L)) (listed (g L) (rank r)) (rank r) (cells (g y)) p := by
  rw [verify,and_eq,inf_at,and_eq,inf_at,output_iff A e hx] at h
  exact ⟨lower_sound A e h.1,locate_sound A e (less r) hx h.2.1,h.2.2⟩

theorem proper (A : Listed K limit (book ch) P) (valid : Exact (see A))
    (e : Params g c s k) (hx : g x = ground P (rank r))
    (v : Displays (g L) (path (see A)) (rank r))
    (t : ∀ i, Same p (cells (g y) i) (A.outputs r i)) :
    (eval g (verify c s k L x y)).atCond p := by
  have u := lower_ok A valid e v p
  have j := located A valid e (less r) hx v p
  rw [verify,and_eq,inf_at,and_eq,inf_at,output_iff A e hx]
  refine ⟨u,j,fun i b q l w => ?_⟩
  have z := side_iff valid (lower_sound A e u) (locate_sound A e (less r) hx j) i b
  exact (z q l).mpr (side_congr (t i) b l w)

theorem graph_exact (A : Listed K limit (book ch) P) (valid : Exact (see A))
    (e : Params g c s k) (hx : g x = ground P (rank r)) :
    (eval g (graph c s k x y)).atCond p ↔ ∀ i, Same p (cells (g y) i) (A.outputs r i) := by
  rw [graph,ex_eq,some_at]
  constructor
  · intro h
    apply (graph_iff valid).mp
    intro q l
    obtain ⟨u,j,w,b⟩ := h q l
    exact ⟨u,j,_,_,sound (L := none) (x := some x) (y := some y) A (e.up w.val) hx b⟩
  intro h q l
  obtain ⟨w,v⟩ := display (path (see A)) (less r)
  exact ⟨q,le_rfl,w,proper (L := none) (x := some x) (y := some y)
    A valid (e.up w.val) hx v (fun i t m => h i t (m.trans l))⟩

end Singular.Signal.Literal
end
