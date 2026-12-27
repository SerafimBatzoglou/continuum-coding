import SingularAdaptCheckFit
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

variable {m : α}

theorem row_iff (cap : CollectsAt top P) (l : w.card ≤ top) (t : a.card ≤ top)
    (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (Literal.row m d x)).atCond p ↔ ∀ z : Iio w, ∀ q ≤ p, ∃ u ≤ q,
      ∃ y : Iio a, (Literal.pairing (g m) z.val y.val).atCond u := by
  rw [Literal.row,forces_all (initial l) cap hd]
  apply forall_congr'
  intro z
  rw [forces_some (initial t) (g := add g (ground P z.val)) (i := some x) hx]
  simp only [test_eq,truth_link]
  rfl

theorem column_iff (cap : CollectsAt top P) (l : w.card ≤ top) (t : a.card ≤ top)
    (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (Literal.column m d x)).atCond p ↔ ∀ y : Iio a, ∀ q ≤ p, ∃ u ≤ q,
      ∃ z : Iio w, (Literal.pairing (g m) z.val y.val).atCond u := by
  rw [Literal.column,forces_all (initial t) cap hx]
  apply forall_congr'
  intro y
  rw [forces_some (initial l) (g := add g (ground P y.val)) (i := some d) hd]
  simp only [test_eq,truth_link]
  rfl

theorem total_present (cap : CollectsAt top P) (l : w.card ≤ top) (t : a.card ≤ top)
    (hx : g x = ground P a) (hd : g d = ground P w) :
    (eval g (Literal.total m d x)).atCond p ↔ Present w a (relate (g m) w a) p := by
  rw [Literal.total,and_eq,inf_at,row_iff cap l t hx hd,column_iff cap l t hx hd]
  constructor
  · rintro ⟨r,c⟩
    refine ⟨fun _ h e => ⟨e.1,e.2.1,Value.down _ h e.2.2⟩,fun _ e => ⟨e.1,e.2.1⟩,?_,?_⟩
    · intro z h q o
      obtain ⟨u,v,y,e⟩ := r ⟨z,h⟩ q o
      exact ⟨u,v,y.val,h,y.property,e⟩
    intro y h q o
    obtain ⟨u,v,z,e⟩ := c ⟨y,h⟩ q o
    exact ⟨u,v,z.val,z.property,h,e⟩
  intro e
  constructor
  · intro z q o
    obtain ⟨u,v,y,d⟩ := e.left _ z.property q o
    exact ⟨u,v,⟨y,d.2.1⟩,d.2.2⟩
  intro y q o
  obtain ⟨u,v,z,d⟩ := e.right _ y.property q o
  exact ⟨u,v,⟨z,d.1⟩,d.2.2⟩

end Singular.Signal.Adapt.Check
end
