import SingularAdaptCheckInitial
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

theorem Runs.ball {e : I → Ordinal.{0}} (r : Runs a e) (h : g i = ground P a)
    (f : Mat (Option α)) :
    (truth (.all i f) g).atCond p ↔ ∀ z, (truth f (add g (ground P (e z)))).atCond p := by
  obtain ⟨m,t,k⟩ := r.family P
  rw [truth_all_family _ _ _ _ (h.trans (ground_eq ..)),← t.iInf_comp,all_at]
  simp only [k]

theorem gap_iff (e : Params g c s k) (l : w ≤ top.ord)
    (hy : g y = ground P b) (hd : g d = ground P w) (p : P) :
    (truth (Literal.gap (c 0) s k y d) g).atCond p ↔ ∀ z : Diagram.O, Initial z → z < w → z ≤ b := by
  have m := (Ordinal.card_le_card l).trans_eq (card_ord _)
  rw [Literal.gap,(initial m).ball hd]
  have step (z : Iio w) :
      (truth ((initialM (some (c 0)) (some s) (some k) none).imp
        (Language.Matrix.mem (some y) none).neg) (add g (ground P z.val))).atCond p ↔
      (Initial z.val → z.val ≤ b) := by
    have j := initial_iff (e.up (ground P z.val)) (d := none)
      ((show z.val < w from z.property).le.trans l) rfl
    rw [truth_imp]
    refine (guarded _ _ _ j).trans ?_
    exact imp_congr_right fun _ => le_test (x := none) (y := some y) rfl hy p
  simp only [step]
  exact ⟨fun h z k e => h ⟨z,e⟩ k,fun h z k => h z.val k z.property⟩

theorem next_value (e : Params g c s k) (l : w ≤ top.ord) (t : b < w)
    (hy : g y = ground P b) (hd : g d = ground P w) (p : P) :
    (truth (nextM (c 0) s k y d) g).atCond p ↔ NextOf b w := by
  simp only [nextM,Compiled.t_and,inf_at,initial_iff e (t.le.trans l) hy,initial_iff e l hd,
    natural_test hy hd,gap_iff e l hy hd,NextOf]

theorem empty_iff (hd : g d = ground P a) (l : a ≤ top.ord) (p : P) :
    (truth (emptyM d) g).atCond p ↔ a = 0 := by
  have m := (Ordinal.card_le_card l).trans_eq (card_ord _)
  rw [emptyM,(initial m).ball hd]
  constructor
  · intro h
    by_contra t
    have z := h ⟨0,pos_of_ne_zero t⟩
    rw [truth,truth] at z
    exact z p le_rfl (eq_refl _ _)
  rintro rfl z
  have h : z.val < (0 : Diagram.O) := z.property
  simp at h

end Singular.Signal.Adapt.Check
end
