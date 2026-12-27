import SingularFirstIdentify
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.First
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open SmallName Internal Value
open FiniteHeight.Template.Boolean (inj inj_subst inj_witness lists list_truth)
open SingularProduct.Moving (Relative)
open SingularProduct.Moving.Bound (onto)
variable {P Q : Type} [Preorder P] [Preorder Q] {μ : Cardinal.{0}}
    {p : P} {β γ : Ordinal.{0}}

open Fol
variable {n : ℕ} [Nonempty P]

def boundF (i : Fin n) : bounded_formula L_ZFC n :=
  bd_ex (Translate.encode (bounded false true) (fun b => if b then 0 else i.succ))

def limitF (i : Fin n) : bounded_formula L_ZFC n :=
  bd_and (ordinalF i) (bd_and (mem' ω' (bd_var i)) (bd_not (boundF i)))

def firstF : bounded_formula L_ZFC 1 :=
  bd_and (limitF 0) (bd_all (bd_imp (mem' (bd_var 0) (bd_var 1)) (bd_not (limitF 0))))

def closed : Fol.sentence L_ZFC := bd_ex (bd_and firstF (claim psi 0))

theorem boundEq (v : Translate.Env P n) (i : Fin n) :
    evalF v (boundF i) = boundedValue (get v i) := by
  unfold evalF
  rw [boundF,boolean_realize_bounded_formula_ex,V_exists]
  apply iSup_congr
  intro w
  erw [Translate.encode_eq]
  congr 1
  funext b
  cases b <;> rfl

theorem limitEq (v : Translate.Env P n) (i : Fin n) :
    evalF v (limitF i) = limitValue (get v i) := by
  have a := ordinalF_eq v i
  have b := boundEq v i
  unfold evalF at a b ⊢
  rw [limitF,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_not,a,b]
  rfl

theorem firstEq (x : Obj P) :
    evalF (P := P) (DVec.cons x DVec.nil) firstF = firstValue x := by
  unfold evalF
  rw [firstF,boolean_realize_bounded_formula_and]
  refine congrArg₂ (· ⊓ ·) (limitEq _ _) ?_
  rw [boolean_realize_bounded_formula]
  apply iInf_congr
  intro y
  rw [boolean_realize_bounded_formula,boolean_realize_bounded_formula_not]
  exact congrArg (fun b : Value P => (y ∈ᴮ x)ᶜ ⊔ bᶜ)
    (limitEq (DVec.cons y (DVec.cons x DVec.nil)) 0)

theorem closedEq (fl : FirstLimit P κ) (h : High P κ) (big : ℵ₀ < κ) (cap : Collects κ P) :
    boolean_realize_sentence (_root_.V (Value P)) closed =
      truth psi.relative (fun _ => SmallName.domain κ P) := by
  unfold closed
  change evalF (P := P) DVec.nil _ = _
  rw [Internal.select _ (ground P κ.ord) _ _ (fun y => (firstEq y).trans (identify fl h big y))]
  exact claim_eq big.le cap _ _ rfl psi

end Singular.Wide.First
end
