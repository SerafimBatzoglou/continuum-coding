import SingularLiteralOrder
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

def report (c : Fin 3 → α) (s k L x d m : α) :=
  (Literal.test (Language.Matrix.mem x d).neg).and ((fit c s k L x d).and
    ((total m d x).and (orderM c L x d m)))

theorem report_iff (A : Listed K limit (book ch) P) (e : Params g c s k)
    (ax : a.card ≤ K) (l : w ≤ K.ord) (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (report c s k L x d m)).atCond p ↔
      ∀ q ≤ p, ∃ r ≤ q, Report (see A) (listed (g L)) (listed (g L) a) a w
        (relate (g m) w a) r := by
  have dw := (Ordinal.card_le_card l).trans_eq (card_ord _)
  constructor
  · intro v q i
    have both := v
    rw [report,and_eq,inf_at,and_eq,inf_at] at both
    obtain ⟨r,j,b⟩ := (fit_eq (L := L) A e l hx hd).mp both.2.1 q i
    have z := Value.down (eval g (report c s k L x d m)) (j.trans i) v
    rw [report,and_eq,inf_at,test_eq,le_test hd hx,and_eq,inf_at,and_eq,inf_at,
      total_present A.cap dw ax hx hd,order_iff A e.correct ax dw hx hd] at z
    exact ⟨r,j,z.1,l,b,z.2.2⟩
  intro v
  apply Value.regular
  intro q i
  obtain ⟨r,j,t⟩ := v q i
  refine ⟨r,j,?_⟩
  rw [report,and_eq,inf_at,test_eq,le_test hd hx,and_eq,inf_at,and_eq,inf_at,
    total_present A.cap dw ax hx hd,order_iff A e.correct ax dw hx hd,fit_eq A e l hx hd]
  exact ⟨t.1,fun u o => ⟨u,le_rfl,t.2.2.1.down o⟩,t.2.2.2⟩

end Singular.Signal.Literal
end
