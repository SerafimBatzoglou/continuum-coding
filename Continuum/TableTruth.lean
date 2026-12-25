module

public import Continuum.GroundTest
public import Continuum.CertificateValues

/-! # The two-valued interpretation of the key and all intermediate tables -/

@[expose] public section
noncomputable section
namespace Continuum.FiniteHeight.Tower.Eval.Truth
open Set Value StationaryName Iteration.Final BooleanTest
open BooleanTest.Truth (join neg dense)

variable {i n : ℕ} {ρ : Cardinal.{0}}

def points {I : Type} (y : I → Value Unit) := {u | (y u).atCond ()}

def value (x : Value Unit) : Bool := by
  classical
  exact decide (x.atCond ())

theorem val_true (x : Value Unit) : value x = true ↔ x.atCond () := by
  classical
  exact decide_eq_true_iff

theorem val_const (b : Bool) : value (Value.const Unit (b = true)) = b :=
  Bool.eq_iff_iff.mpr (val_true _)

theorem read (x : Value Unit) (R : Bool → Value Unit) :
    (reads x R).atCond () ↔ (R (value x)).atCond () := by
  have h : (lit x (value x)).atCond () := by
    cases e : value x
    · exact fun _ _ a => Bool.false_ne_true (e.symm.trans ((val_true _).mpr a))
    · exact (val_true _).mp e
  rw [reads,join]
  exact ⟨fun ⟨_,a,b⟩ => lit_unique a h ▸ b,fun b => ⟨_,h,b⟩⟩

theorem dig {I : Type} (y : I → Value Unit) (l : I) :
    digit (points y) l = value (y l) :=
  Bool.eq_iff_iff.mpr ((digit_iff ..).trans (val_true _).symm)

theorem key (y : Points 1 → Value Unit) :
    (selectKey y).atCond () ↔ Selector Syntax.E (points y) := by
  simp only [selectKey,all_at,read,Selector,Syntax.E,dig,BooleanTest.Truth.test_iff]

theorem club {c : Name ρ Unit} (h : ClubAt c ()) : IsClub (points c) := by
  apply (Language.club_iff _).mpr
  constructor
  · intro i
    obtain ⟨j,hj⟩ := (join _).mp (h.1 i)
    exact ⟨j.val,j.property.not_gt,hj⟩
  · rintro i ⟨⟨j,l,m⟩,a⟩
    apply h.2 () le_rfl i ((join _).mpr ⟨⟨j,l⟩,m⟩)
    intro k u
    obtain ⟨v,g,b,d⟩ := a k u
    exact (join _).mpr ⟨⟨v,g,b⟩,d⟩

def tab (Z : Cells i Unit) : Tab i := by
  classical
  exact fun u v => if (Z u v true).atCond () then some true else
    if (Z u v false).atCond () then some false else none

theorem tab_iff {Z : Cells i Unit} (h : Functional Z ()) (u v b) :
    tab Z u v = some b ↔ (Z u v b).atCond () := by
  cases b
  · by_cases w : (Z u v true).atCond ()
    · have no : ¬ (Z u v false).atCond () := fun m => Bool.false_ne_true (h () le_rfl _ _ _ _ m w)
      simp [tab,w,no]
    · simp [tab,w]
  · simp [tab]

theorem tab_eq {Z : Cells i Unit} (h : Functional Z ()) : checkTab (tab Z) = Z := by
  funext u v b
  exact Value.ext fun _ => tab_iff h u v b

theorem hit_check (W : Tab (n+1)) (a : Table.Address (base (n+1))) (b : Bool) :
    (hit (P := Unit) (checkTab W) a b).atCond () ↔ W.Read a b := by
  rw [hit,dense,Table.read_fixed (regular n) W a b (Table.enumeration a)]
  constructor
  · rintro ⟨c,h,m⟩
    exact ⟨points c,club h,fun j l => m () le_rfl _ l⟩
  · rintro ⟨C,h,m⟩
    exact ⟨_,ground h (),fun _ _ => m⟩

theorem step_check (W : Tab (n+1)) (U : Tab (n+1+1)) :
    step (P := Unit) (checkTab W) (checkTab U) () ↔ Step W U := by
  simp only [step,Step,read,hit_check]
  refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun b => ?_
  have eq : value (checkTab U u v b) = decide (U u v = some b) :=
    by rw [Bool.eq_iff_iff,val_true,decide_eq_true_iff]; rfl
  rw [eq]

theorem supply_functional {y : Points 1 → Value Unit} {Z : Cells (n+1) Unit}
    (h : supply y n Z ()) : Functional Z () := by
  cases n <;> rw [supply] at h <;> exact h.1

theorem supply_check (y : Points 1 → Value Unit) (W : Tab (n+1)) :
    supply y n (checkTab W) () ↔ Supply (points y) n W := by
  induction n with
  | zero =>
    rw [supply,Supply]
    exact ⟨fun h u v b => h.2 u v b () le_rfl,
      fun h => ⟨(checked () W).functional,fun u v b _ _ => h u v b⟩⟩
  | succ n ih =>
    rw [supply,Supply]
    constructor
    · rintro ⟨_,Z,h,m⟩
      have e := tab_eq (supply_functional h)
      exact ⟨tab Z,(ih _).mp (by rw [e]; exact h),(step_check ..).mp (by rw [e]; exact m)⟩
    · rintro ⟨U,h,m⟩
      exact ⟨(checked () W).functional,checkTab U,(ih U).mpr h,(step_check ..).mpr m⟩

end Continuum.FiniteHeight.Tower.Eval.Truth
end
