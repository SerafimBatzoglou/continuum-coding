import SingularBlocksMeaning
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Blocks
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open Ordinal
open First (bounded guard noBound band)

open SmallName Internal Value
open BooleanTest.Game (left_at right_at)
open SmallName.Compiled (t_and t_mem)
variable {P : Type} [Preorder P] [Nonempty P] {p : P}
    {β : Ordinal.{0}} {n : ℕ} {μ : Cardinal.{0}}

def Good (n : ℕ) (β : Ordinal.{0}) (w : Candidates κ P) (p : P) :=
  ∀ q ≤ p, ∀ α : Type, ∀ k o b : α, ∀ v : α → Obj P,
    (v k =ᴮ ground P β).atCond q → (v o =ᴮ ground P ω).atCond q →
    v b = w.val → (truth (low n k o b) v).atCond q

theorem small (n : ℕ) (inf : ℵ₀ ≤ κ) (sm : β.card ≤ κ) (h : First.Ceiling β μ p) :
    ∃ w : Candidates κ P, Good n β w p := by
  obtain ⟨w,d⟩ := First.escape inf sm h
  refine ⟨w,?_⟩
  intro q l α k o b v e _ m
  let f (i : Bool) := if i then b else k
  have a := d Bool false true (Param.pair (ground P β) w.val) (eq_refl _ _) rfl
  have t : (truth (First.bounded k b) v).atCond q := by
    rw [show First.bounded k b = (First.bounded false true).rename f from rfl,truth_rename]
    apply truth_subst _ (Value.down _ l a)
    intro i
    cases i
    · exact eq_flip e
    · change (w.val =ᴮ v b).atCond q
      rw [m]
      exact eq_refl _ _
  cases n with
  | zero => exact t
  | succ n =>
    rw [low,truth_or]
    exact left_at t

end Singular.Wide.Blocks
end
