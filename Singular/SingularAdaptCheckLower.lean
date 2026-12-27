import SingularAdaptCheckDisplay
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

theorem located (A : Built top book P) (exact : Exact (see A))
    (e : Params g c s k) (ax : a.card ≤ top) (hx : g x = ground P a)
    (v : Displays (g L) (path (see A)) a) (p : P) :
    (eval g (locateM c s k L x)).atCond p := by
  have ax' : a < limit.ord := lt_ord.mpr (Order.lt_succ_iff.mpr ax)
  have l := shortWidth ax'
  apply locate_ok A e ax hx
  · rw [v.2]
    exact exact.1 _ _
  intro r
  have e₁ := v.meaning A ax r
  have z (i) (m : i < widthAt a) : Means (see A) (Literal.listed (g L) i) i r := by
    have j := m.trans_le l
    rw [v.1 _ j]
    exact path_exact _ (j.trans Adapt.below) _
  refine ⟨(valid ax').small,l,(fits_iff exact e₁ z).mpr rfl,unmixed _ ax' r,?_⟩
  intro i y j w t k m n
  exact (Adapt.order_iff exact (e₁.down k) ((z i m.1).down k) ((z j n.1).down k)
    m n y w).mpr Iff.rfl

theorem lower_sound (A : Built top book P) (e : Params g c s k)
    (h : (eval g (Literal.low c s k L)).atCond p) : ListAt (see A) (Literal.listed (g L)) p := by
  rw [Literal.low,forces_all (initial (card_ord top).le) A.bounds.cap e.last] at h
  intro i l
  exact locate_sound (L := some L) (x := none) A (e.up (ground P i))
    (lt_ord.mp l).le rfl (h ⟨i,l⟩)

theorem lower_ok (A : Built top book P) (valid : Exact (see A))
    (e : Params g c s k) (v : Displays (g L) (path (see A)) a) (p : P) :
    (eval g (Literal.low c s k L)).atCond p := by
  rw [Literal.low,forces_all (initial (card_ord top).le) A.bounds.cap e.last]
  intro i
  exact located (L := some L) (x := none) A valid (e.up (ground P i.val))
    (lt_ord.mp i.property).le rfl (v.lower i.property) p

end Singular.Signal.Adapt.Check
end
