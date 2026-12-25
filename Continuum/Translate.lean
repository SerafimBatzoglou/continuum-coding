import Continuum.BooleanMatrix
import Flypitch4.Zfc

/-! # The bounded membership grammar in the first-order language of the model theorem -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]

namespace Translate
open Fol
variable {n : ℕ} {α : Type}

def shift (s : α → Fin n) : Option α → Fin (n+1)
  | none => 0
  | some a => (s a).succ

/-- All terms are variables. No set-theoretic function symbols are used. -/
def encode : {α : Type} → {n : ℕ} → Language.Matrix α → (α → Fin n) → bounded_formula L_ZFC n
  | _, _, .eq i j, s => bd_equal (bd_var (s i)) (bd_var (s j))
  | _, _, .mem i j, s => mem' (bd_var (s i)) (bd_var (s j))
  | _, _, .neg f, s => bd_not (encode f s)
  | _, _, .and f g, s => bd_and (encode f s) (encode g s)
  | _, _, .all i f, s =>
    bd_all (bd_imp (mem' (bd_var 0) (bd_var (s i).succ)) (encode f (shift s)))

abbrev Env (P : Type) [Preorder P] [Nonempty P] (n : ℕ) :=
  DVec (_root_.V (Value P)) n

def read (s : α → Fin n) (v : Env P n) (i : α) : Obj P :=
  v.nth (s i).val (s i).isLt

theorem shift_read (s : α → Fin n) (v : Env P n) (x : Obj P) :
    read (shift s) (P := P) (DVec.cons x v) = Language.Matrix.add (read s v) x := by
  funext i
  cases i <;> rfl

theorem encode_eq (f : Language.Matrix α) (s : α → Fin n) (v : Env P n) :
    boolean_realize_bounded_formula v (encode f s) DVec.nil = truth f (read s v) := by
  induction f generalizing n with
  | mem => rw [encode,truth]; rfl
  | eq => rw [encode,truth]; rfl
  | neg f ih => rw [encode,boolean_realize_bounded_formula_not,ih,truth]
  | and f g ih jh => rw [encode,boolean_realize_bounded_formula_and,ih,jh,truth]
  | all i f ih =>
    rw [encode,boolean_realize_bounded_formula,truth]
    apply iInf_congr
    intro x
    rw [boolean_realize_bounded_formula,ih]
    erw [shift_read s v x]
    rfl

theorem forced_iff (f : Language.Matrix α) (s : α → Fin n) (v : Env P n)
    (x : α → SmallName κ P) (env : read s v = interpretation ∘ x) (p : P) :
    cone p ≤ boolean_realize_bounded_formula v (encode f s) DVec.nil ↔ check f x p := by
  rw [encode_eq,env,le_cone,check_value]

end Translate

end Continuum.SmallName
end
