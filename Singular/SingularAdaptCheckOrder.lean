import SingularAdaptCheckCompare
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt.Check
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

open Address (box edgeM)
open Diagram (Present number)
open Literal (test someIn implies signed entry listed numberTerm fixed totalM together allPairs branch onLevel allNodes after eventual initialM gap nextM emptyM readM witness fit pairing relate row column total chooseBit compareM orderM report points withMap locateM low goes CoversLevels Consistent toThrough node request pairM edgesM walk forBit output verify graph signed_truth member_sign two_imp four_imp guarded le_test natural_test eq_test or_test left_at right_at node_has)

variable {A : Built top book P}
  {c : Fin 3 → α}

variable {s k d x y L : α} {w u : Diagram.O}

variable {m z l t : α} {v : Diagram.O}

theorem order_all (A : Built top book P) (h : LevelsAt g c)
    (ax : a.card ≤ top) (dw : w.card ≤ top) (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (orderM c L x d m)).atCond p ↔
      ∀ y : Iio w, ∀ z : Iio a, ∀ l : Iio w, ∀ t : Iio a, ∀ q ≤ p,
        (Literal.pairing (g m) y.val z.val).atCond q → (Literal.pairing (g m) l.val t.val).atCond q →
        Adapt.Read (see A) q (Literal.listed (g L) a) (Literal.listed (g L) y.val) (Literal.listed (g L) l.val)
          (Literal.listed (g L) a) 4 (decide (z.val < t.val)) := by
  unfold orderM
  rw [forces_all (initial dw) A.bounds.cap (i := d)
    (g := g) hd]
  apply forall_congr'
  intro y
  rw [forces_all (initial ax) A.bounds.cap (i := (some x))
    (g := (add g (ground P y.val))) hx]
  apply forall_congr'
  intro z
  rw [forces_all (initial dw) A.bounds.cap (i := (some (some d)))
    (g := (add (add g (ground P y.val)) (ground P z.val))) hd]
  apply forall_congr'
  intro l
  rw [forces_all (initial ax) A.bounds.cap (i := (some (some (some x))))
    (g := (add (add (add g (ground P y.val)) (ground P z.val)) (ground P l.val))) hx]
  apply forall_congr'
  intro t
  exact compare_value A (addLevels (addLevels (addLevels (addLevels h _) _) _) _) (a := a) (b := y.val)
    (u := z.val) (w := l.val) (v := t.val) hx rfl rfl rfl rfl

theorem order_iff (A : Built top book P) (h : LevelsAt g c)
    (ax : a.card ≤ top) (dw : w.card ≤ top) (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (orderM c L x d m)).atCond p ↔
      ChecksOrder (see A) (Literal.listed (g L)) (Literal.listed (g L) a) (relate (g m) w a) p := by
  rw [order_all A h ax dw hx hd]
  constructor
  · intro e y z l t q k i j
    exact e ⟨y,i.1⟩ ⟨z,i.2.1⟩ ⟨l,j.1⟩ ⟨t,j.2.1⟩ q k i.2.2 j.2.2
  intro e y z l t q k i j
  exact e k ⟨y.property,z.property,i⟩ ⟨l.property,t.property,j⟩

end Singular.Signal.Adapt.Check
end
