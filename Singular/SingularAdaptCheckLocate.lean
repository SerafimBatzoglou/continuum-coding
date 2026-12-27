import SingularAdaptCheckMap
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

theorem withMap_sound (A : Built top book P) (e : Params g c s k)
    (ax : a.card ≤ top) (l : w ≤ top.ord) (hx : g x = ground P a) (hd : g d = ground P w)
    (h : (eval g (withMap c s k L x d)).atCond p) :
    ∃ r ≤ p, ∃ N, Report (see A) (Literal.listed (g L)) (Literal.listed (g L) a) a w N r := by
  rw [withMap,ex_eq,some_at] at h
  obtain ⟨q,b,z,t⟩ := h p le_rfl
  obtain ⟨r,m,i⟩ := (report_iff (L := some L) (x := some x) (d := some d) (m := none)
    A (e.up z.val) ax l hx hd).mp t q le_rfl
  exact ⟨r,m.trans b,_,i⟩

theorem withMap_ok (A : Built top book P) (e : Params g c s k)
    (ax : a.card ≤ top) (hx : g x = ground P a) (hd : g d = ground P (widthAt a))
    (h : ∀ p, Report (see A) (Literal.listed (g L)) (Literal.listed (g L) a) a (widthAt a) (mapping (see A) a) p) :
    (eval g (withMap c s k L x d)).atCond p := by
  obtain ⟨z,b⟩ := realize_map A ax
  have l : widthAt a ≤ top.ord := shortWidth (lt_ord.mpr (Order.lt_succ_iff.mpr ax))
  rw [withMap,ex_eq,some_at]
  intro q t
  refine ⟨q,le_rfl,z,?_⟩
  rw [report_iff (L := some L) (x := some x) (d := some d) (m := none)
    A (e.up z.val) ax l hx hd]
  change ∀ r ≤ q, ∃ v ≤ r, Report (see A) (Literal.listed (g L)) (Literal.listed (g L) a) a (widthAt a)
    (relate z.val (widthAt a) a) v
  rw [b]
  exact fun r _ => ⟨r,le_rfl,h r⟩

theorem locate_sound (A : Built top book P) (e : Params g c s k)
    (ax : a.card ≤ top) (hx : g x = ground P a)
    (h : (eval g (locateM c s k L x)).atCond p) :
    Locates (see A) (Literal.listed (g L)) (Literal.listed (g L) a) a p := by
  rw [locateM,and_eq,inf_at,branch_iff A e.correct hx,or_eq] at h
  refine ⟨h.1,fun q l => ?_⟩
  obtain ⟨u,m,z|z⟩ := h.2 q l
  · obtain ⟨r,t,N,b⟩ := withMap_sound A e ax le_rfl hx e.last z
    exact ⟨r,t.trans m,_,N,b⟩
  rw [forces_some (initial (card_ord top).le) e.last] at z
  obtain ⟨v,t,i,b⟩ := z u le_rfl
  obtain ⟨r,y,N,j⟩ := withMap_sound (x := some x) (L := some L) (d := none) A
    (e.up (ground P i.val)) ax (show i.val < top.ord from i.property).le hx rfl b
  exact ⟨r,y.trans (t.trans m),_,N,j⟩

theorem locate_ok (A : Built top book P) (e : Params g c s k)
    (ax : a.card ≤ top) (hx : g x = ground P a)
    (b : legal (see A) (Literal.listed (g L) a) p)
    (h : ∀ p, Report (see A) (Literal.listed (g L)) (Literal.listed (g L) a) a (widthAt a) (mapping (see A) a) p) :
    (eval g (locateM c s k L x)).atCond p := by
  rw [locateM,and_eq,inf_at,branch_iff A e.correct hx,or_eq]
  refine ⟨b,?_⟩
  rcases (show widthAt a ≤ top.ord from shortWidth (lt_ord.mpr (Order.lt_succ_iff.mpr ax))).eq_or_lt with z|z
  · exact left_at (withMap_ok A e ax hx (e.last.trans (congrArg (ground P) z.symm)) h)
  apply right_at
  rw [forces_some (initial (card_ord top).le) e.last]
  intro q l
  exact ⟨q,le_rfl,⟨widthAt a,z⟩,withMap_ok (L := some L) (x := some x) (d := none)
    A (e.up (ground P (widthAt a))) ax hx rfl h⟩

end Singular.Signal.Adapt.Check
end
