import Continuum.BooleanLaws
import Flypitch4.Zfc

/-! # Equality and membership in the Boolean-valued model of ZFC -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]

instance : NontrivialCompleteBooleanAlgebra (Value P) where
  __ := Value.algebra
  bot_lt_top := by
    obtain ⟨p⟩ := ‹Nonempty P›
    exact lt_of_le_of_ne bot_le fun h =>
      (show ¬ Value.atCond (⊥ : Value P) p from id) (by rw [h]; trivial)

theorem models (P : Type) [Preorder P] [Nonempty P] :
    Fol.all_forced_in ⊤ (_root_.V (Value P)) ZFC := bSet_models_ZFC

def interpretation : SmallName κ P → bSet (Value P)
  | .node I _ a x => .mk I (fun i => interpretation (x i)) (fun i => cone (a i))

theorem same_value (x y : SmallName κ P) (p : P) :
    (bSet.bv_eq x.interpretation y.interpretation).atCond p ↔ same x y p := by
  induction x generalizing y p with
  | node I h a x ih =>
    cases y with
    | node J k b y =>
      rw [interpretation,interpretation,bSet.bv_eq,inf_at,same]
      simp only [all_at,imp,joint_at,joint,exists_at,dense,ih]

theorem member_value (x y : SmallName κ P) (p : P) :
    (bSet.mem x.interpretation y.interpretation).atCond p ↔ member x y p := by
  cases y
  rw [interpretation,bSet.mem,member]
  simp only [exists_at,dense,same_value]

end Continuum.SmallName
end
