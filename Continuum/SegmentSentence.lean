import Continuum.RelativeTheories

/-! # A closed sentence for a fixed good definition on the full power set -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Relative
open Cardinal Language SmallName SmallName.Internal Value bSet Fol
open Preparation StationaryName Large
open Values (Jech32 Jech615)
open Template Raised Raised.ListAt

variable {P : Type} [Preorder P] [Nonempty P] {m n : ℕ}

variable (v : Translate.Env P n) (f g : bounded_formula L_ZFC n)

def subF (x y : Fin n) := Translate.encode (Language.Matrix.subset x y) id
def edgeF (e x y : Fin n) := Translate.encode (Language.Matrix.link e x y) id

def askF (φ : Existential Bool) (k a : Fin n) : bounded_formula L_ZFC n :=
  bd_ex (Translate.encode φ.check (Translate.shift (Ideal.inputs k a)))

theorem sub_value (x y : Fin n) : evalF v (subF x y) = get v x ⊆ᴮ get v y := by
  unfold evalF subF
  rw [Translate.encode_eq,Template.Boolean.truth_sub]
  rfl

theorem edge_value (e x y : Fin n) :
    evalF v (edgeF e x y) = predecessor (get v e) (get v x) (get v y) := by
  unfold evalF edgeF
  rw [Translate.encode_eq,truth_link]
  rfl

theorem ask_value (φ : Existential Bool) (k a : Fin n) :
    evalF v (askF φ k a) = existsIn (Ideal.inputs (get v k) (get v a)) φ (fun _ => ⊤) := by
  unfold evalF askF existsIn
  rw [boolean_realize_bounded_formula_ex,V_exists]
  apply iSup_congr
  intro w
  erw [Translate.encode_eq,Translate.shift_read,top_inf_eq]
  have h : Translate.read (Ideal.inputs k a) v = Ideal.inputs (get v k) (get v a) := by
    funext i
    cases i <;> rfl
  rw [h]

theorem and_value : evalF v (bd_and f g) = evalF v f ⊓ evalF v g :=
  boolean_realize_bounded_formula_and
theorem or_value : evalF v (bd_or f g) = evalF v f ⊔ evalF v g :=
  boolean_realize_bounded_formula_or
theorem not_value : evalF v (bd_not f) = (evalF v f)ᶜ :=
  boolean_realize_bounded_formula_not
theorem imp_value : evalF v (bd_imp f g) = (evalF v f ⟹ evalF v g) := rfl
theorem eq_value (x y : Fin n) :
    evalF v (bd_equal (bd_var x) (bd_var y)) = get v x =ᴮ get v y := rfl
theorem mem_value (x y : Fin n) :
    evalF v (mem' (bd_var x) (bd_var y)) = get v x ∈ᴮ get v y := rfl
theorem all_value (a : bounded_formula L_ZFC (n+1)) :
    evalF v (bd_all a) = ⨅ x : Obj P, evalF (P := P) (DVec.cons x v) a := rfl
theorem ex_value (a : bounded_formula L_ZFC (n+1)) :
    evalF v (bd_ex a) = ⨆ x : Obj P, evalF (P := P) (DVec.cons x v) a :=
  boolean_realize_bounded_formula_ex

/-- The two outer variables are E and K, in that order. -/
def orderedF : bounded_formula L_ZFC 2 :=
  bd_and (bd_all (bd_all (bd_imp (edgeF 2 1 0) (bd_and (subF 1 3) (subF 0 3)))))
  (bd_and (bd_all (bd_all (bd_imp (edgeF 2 1 0) (bd_not (bd_equal (bd_var 1) (bd_var 0))))))
  (bd_and (bd_all (bd_all (bd_all
    (bd_imp (bd_and (edgeF 3 2 1) (edgeF 3 1 0)) (edgeF 3 2 0)))))
  (bd_all (bd_all (bd_imp (bd_and (subF 1 3) (subF 0 3))
    (bd_or (edgeF 2 1 0) (bd_or (bd_equal (bd_var 1) (bd_var 0)) (edgeF 2 0 1))))))))

def leastF : bounded_formula L_ZFC 2 :=
  bd_all (bd_imp
    (bd_ex (bd_and (subF 0 3) (mem' (bd_var 0) (bd_var 1))))
    (bd_ex (bd_and (subF 0 3) (bd_and (mem' (bd_var 0) (bd_var 1))
      (bd_not (bd_ex (bd_and (mem' (bd_var 0) (bd_var 2)) (edgeF 3 0 1))))))))

def goodF (φ : Existential Bool) : bounded_formula L_ZFC 2 :=
  bd_all (bd_biimp (askF φ 2 0) (bd_ex (bd_and (subF 0 3)
    (bd_all (bd_biimp (mem' (bd_var 0) (bd_var 2)) (edgeF 3 0 1))))))

def witness (m : ℕ) (φ : Existential Bool) : sentence L_ZFC :=
  bd_ex (bd_and (level m 0)
    (bd_ex (bd_and orderedF (bd_and leastF (goodF φ)))))

end Continuum.FiniteHeight.Relative
end
