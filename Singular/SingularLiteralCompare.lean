import SingularLiteralTotal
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

def chooseBit (z t : α) (f : Bool → Existential α) :=
  let h := Language.Matrix.mem z t
  (implies h (f true)).and (implies h.neg (f false))

theorem choose_iff (h : g z = ground P u) (e : g t = ground P v)
    (f : Bool → Existential α) :
    (eval g (chooseBit z t f)).atCond p ↔ (eval g (f (decide (u < v)))).atCond p := by
  rw [chooseBit,and_eq,inf_at,imp_eq,imp_eq,imp,imp,
    guarded _ _ _ (natural_test h e),guarded _ _ _ (le_test e h)]
  by_cases a : u < v
  · simp [a,a.not_ge]
  simp [a,le_of_not_gt a]

def compareM (c : Fin 3 → α) (L x m y z l t : α) :=
  implies (Language.Matrix.link m y z) (implies (Language.Matrix.link m l t)
    (chooseBit z t (readM c L x y l x 4)))

theorem compare_value (A : Listed K limit (book ch) P) (h : LevelsAt g c)
    (hx : g x = ground P a) (hy : g y = ground P b) (hz : g z = ground P u)
    (hl : g l = ground P w) (ht : g t = ground P v) :
    (eval g (compareM c L x m y z l t)).atCond p ↔
      ∀ q ≤ p, (pairing (g m) b u).atCond q → (pairing (g m) w v).atCond q →
       Diagram.Read (see A) q (listed (g L) a) (listed (g L) b) (listed (g L) w)
         (listed (g L) a) 4 (decide (u < v)) := by
  rw [compareM,imp_eq,imp_eq,imp,imp,two_imp,truth_link,truth_link,hy,hz,hl,ht]
  simp only [choose_iff hz ht,read_value A h hx hy hl hx,pairing]

end Singular.Signal.Literal
end
