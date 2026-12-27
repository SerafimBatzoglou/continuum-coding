import SingularBlocksHeight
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

open First (limitValue limitSubst lowerBand High limitF limitEq)
open SingularProduct (AllReg)
open Fol
variable {x : Obj P} {d : ℕ}

def tallF : ℕ → {d : ℕ} → Fin d → bounded_formula L_ZFC d
  | 0, _, i => First.limitF i
  | m+1, _, i => bd_and (First.limitF i)
    (bd_ex (bd_and (mem' (bd_var 0) (bd_var i.succ)) (tallF m 0)))

def leastF (m : ℕ) : bounded_formula L_ZFC 1 :=
  bd_and (tallF m 0) (bd_all (bd_imp (mem' (bd_var 0) (bd_var 1)) (bd_not (tallF m 0))))

def closed (m : ℕ) : Fol.sentence L_ZFC := bd_ex (bd_and (leastF m) (claim (sentence m) 0))

theorem tallEq (m : ℕ) (v : Translate.Env P d) (i : Fin d) :
    evalF v (tallF m i) = tall m (get v i) := by
  induction m generalizing d with
  | zero => exact First.limitEq _ _
  | succ m ih =>
    unfold evalF
    rw [tallF,tall,boolean_realize_bounded_formula_and,
      boolean_realize_bounded_formula_ex,V_exists]
    refine congrArg₂ (· ⊓ ·) (First.limitEq _ _) ?_
    apply iSup_congr
    intro y
    rw [boolean_realize_bounded_formula_and]
    exact congrArg (fun v' : Value P => y ∈ᴮ get v i ⊓ v') (ih (DVec.cons y v) 0)

theorem leastEq (m : ℕ) (x : Obj P) :
    evalF (P := P) (DVec.cons x DVec.nil) (leastF m) = least m x := by
  unfold evalF
  rw [leastF,boolean_realize_bounded_formula_and]
  refine congrArg₂ (· ⊓ ·) (tallEq _ _ _) ?_
  rw [boolean_realize_bounded_formula]
  apply iInf_congr
  intro y
  rw [boolean_realize_bounded_formula,boolean_realize_bounded_formula_not]
  exact congrArg (fun b : Value P => (y ∈ᴮ x)ᶜ ⊔ bᶜ)
    (tallEq m (DVec.cons y (DVec.cons x DVec.nil)) 0)

theorem closedEq (r : AllReg P) (cap : Collects (apex n) P) :
    boolean_realize_sentence (_root_.V (Value P)) (closed n) =
      truth (sentence n).relative (fun _ => SmallName.domain (apex n) P) := by
  unfold closed
  change evalF (P := P) DVec.nil _ = _
  rw [Internal.select _ (ground P (apex n).ord) _ _
    (fun y => (leastEq n y).trans (unique r n y))]
  exact claim_eq (big n).le cap _ _ rfl (sentence n)

end Singular.Wide.Blocks
end
