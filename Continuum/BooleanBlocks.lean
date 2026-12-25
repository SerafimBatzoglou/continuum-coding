import Continuum.BooleanMatrix
import Continuum.Relativize
import Flypitch4.Zfc

/-! # Finite blocks over a Boolean-valued set with coefficient one -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]

open scoped bSet
open Language.Matrix

variable {α β I : Type} {n : ℕ}

theorem truth_rename (f : α → β) (b : Language.Matrix α) (v : β → Obj P) :
    truth (b.rename f) v = truth b (v ∘ f) := by
  induction b generalizing β with
  | mem => simp only [rename,truth,Function.comp_apply]
  | eq => simp only [rename,truth,Function.comp_apply]
  | neg _ ih => simp only [rename,truth,ih]
  | and _ _ ih jh => simp only [rename,truth,ih,jh]
  | all i b ih =>
    rw [rename,truth,truth]
    apply iInf_congr
    intro x
    rw [ih]
    have eq : add v x ∘ Option.map f = add (v ∘ f) x := by
      funext a
      cases a <;> rfl
    rw [eq]
    rfl

def family (y : I → Obj P) : Obj P := bSet.mk I y (fun _ => ⊤)

theorem truth_ex (b : α) (f : Language.Matrix (Option α)) (v : α → Obj P)
    (y : I → Obj P) (hy : v b = family y) :
    truth (Language.Matrix.ex b f) v = ⨆ i, truth f (add v (y i)) := by
  rw [Language.Matrix.ex,truth,all_truth,hy]
  simp only [family,bSet.bval,bSet.func,_root_.imp,compl_top,bot_sup_eq,
    truth,compl_iInf,compl_compl]
  rfl

theorem truth_vec (b : α) (f : Language.Matrix (α ⊕ Fin n)) (v : α → Obj P)
    (y : I → Obj P) (hy : v b = family y) :
    truth (vec b f) v = ⨆ g : Fin n → I, truth f (Sum.elim v (y ∘ g)) := by
  induction n generalizing α with
  | zero =>
    rw [vec,truth_rename]
    have eq (g : Fin 0 → I) : v ∘ Sum.elim id Fin.elim0 = Sum.elim v (y ∘ g) := by
      funext j
      rcases j with _|j
      · rfl
      · exact Fin.elim0 j
    exact le_antisymm (le_iSup_of_le Fin.elim0 (by rw [eq Fin.elim0]))
      (iSup_le fun g => by rw [eq g])
  | succ n ih =>
    rw [vec,truth_ex _ _ _ y hy]
    have step (i : I) :
        truth (vec (some b) (f.rename shiftVec)) (add v (y i)) =
          ⨆ g : Fin n → I, truth f (Sum.elim v (y ∘ Fin.cons i g)) := by
      rw [ih (some b) _ (add v (y i)) hy]
      apply iSup_congr
      intro g
      rw [truth_rename]
      congr 1
      funext j
      rcases j with _|j
      · rfl
      · cases j using Fin.cases <;> rfl
    simp only [step]
    exact le_antisymm (iSup_le fun i => iSup_le fun g => le_iSup_of_le (Fin.cons i g) le_rfl)
      (iSup_le fun g => le_iSup_of_le (g 0)
        (le_iSup_of_le (Fin.tail g) (by rw [Fin.cons_self_tail])))

theorem truth_block {X : Type} (e : X ≃ Fin n) (b : α) (f : Language.Matrix (α ⊕ X))
    (v : α → Obj P) (y : I → Obj P) (hy : v b = family y) :
    truth (block e b f) v = ⨆ g : X → I, truth f (Sum.elim v (y ∘ g)) := by
  rw [block,truth_vec _ _ _ y hy]
  have eq (g : Fin n → I) :
      Sum.elim v (y ∘ g) ∘ Sum.map id e = Sum.elim v (y ∘ (g ∘ e)) := by
    funext i
    cases i <;> rfl
  simp only [truth_rename,eq]
  refine le_antisymm (iSup_le fun g => le_iSup_of_le (g ∘ e) le_rfl) ?_
  exact iSup_le fun g => le_iSup_of_le (g ∘ e.symm) (by simp [Function.comp_assoc])

end Continuum.SmallName
end
