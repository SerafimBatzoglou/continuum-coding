import SingularLiteralInitial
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

theorem Runs.ball {e : I → Ordinal.{0}} (r : Runs a e) (h : g i = ground P a)
    (f : Mat (Option α)) :
    (truth (.all i f) g).atCond p ↔ ∀ z, (truth f (add g (ground P (e z)))).atCond p := by
  obtain ⟨m,t,k⟩ := r.family P
  rw [truth_all_family _ _ _ _ (h.trans (ground_eq ..)),← t.iInf_comp,all_at]
  simp only [k]

def gap (o s k y d : α) :=
  Language.Matrix.all d ((initialM (some o) (some s) (some k) none).imp
    (Language.Matrix.mem (some y) none).neg)

theorem gap_iff (e : Params g c s k) (l : w ≤ K.ord)
    (hy : g y = ground P b) (hd : g d = ground P w) (p : P) :
    (truth (gap (c 0) s k y d) g).atCond p ↔ ∀ z : Diagram.O, z = z.card.ord → z < w → z ≤ b := by
  have m := (Ordinal.card_le_card l).trans_eq (card_ord _)
  rw [gap,(initial m).ball hd]
  have step (z : Iio w) :
      (truth ((initialM (some (c 0)) (some s) (some k) none).imp
        (Language.Matrix.mem (some y) none).neg) (add g (ground P z.val))).atCond p ↔
      (z.val = z.val.card.ord → z.val ≤ b) := by
    have j := initial_iff (e.up (ground P z.val)) (d := none)
      ((show z.val < w from z.property).le.trans l) rfl
    rw [truth_imp]
    refine (guarded _ _ _ j).trans ?_
    exact imp_congr_right fun _ => le_test (x := none) (y := some y) rfl hy p
  simp only [step]
  exact ⟨fun h z k e => h ⟨z,e⟩ k,fun h z k => h z.val k z.property⟩

def nextM (o s k y d : α) : Mat α :=
  (initialM o s k y).and ((initialM o s k d).and
    ((Language.Matrix.mem y d).and (gap o s k y d)))

theorem next_value (e : Params g c s k) (l : w ≤ K.ord) (t : b < w)
    (hy : g y = ground P b) (hd : g d = ground P w) (p : P) :
    (truth (nextM (c 0) s k y d) g).atCond p ↔ Diagram.Next b w := by
  simp only [nextM,Compiled.t_and,inf_at,initial_iff e (t.le.trans l) hy,initial_iff e l hd,
    natural_test hy hd,gap_iff e l hy hd,Diagram.Next]

def emptyM (d : α) := Language.Matrix.all d (Language.Matrix.eq none none).neg

theorem empty_iff (hd : g d = ground P a) (l : a ≤ K.ord) (p : P) :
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

end Singular.Signal.Literal
end
