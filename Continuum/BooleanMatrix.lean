import Continuum.BooleanNames
import Flypitch4.Zfc

/-! # All bounded formulas agree with Boolean semantics over the full universe -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]

variable {α : Type} {p q : P}

abbrev Obj (P : Type) [Preorder P] [Nonempty P] := bSet (Value P)

def truth : {α : Type} → Matrix α → (α → Obj P) → Value P
  | _, .eq i j, v => v i =ᴮ v j
  | _, .mem i j, v => v i ∈ᴮ v j
  | _, .neg f, v => (truth f v)ᶜ
  | _, .and f g, v => truth f v ⊓ truth g v
  | _, .all i f, v => ⨅ x : Obj P, x ∈ᴮ v i ⟹ truth f (Matrix.add v x)

theorem eq_flip {x y : Obj P} (h : (x =ᴮ y).atCond p) : (y =ᴮ x).atCond p := by
  rw [bSet.bv_eq_symm]
  exact h

theorem eq_trans {x y z : Obj P} (h : (x =ᴮ y).atCond p) (k : (y =ᴮ z).atCond p) :
    (x =ᴮ z).atCond p := (bSet.bv_eq_trans (x := x) (y := y) (z := z)) p ⟨h,k⟩

theorem mem_subst {x y a b : Obj P} (h : (x =ᴮ a).atCond p) (k : (y =ᴮ b).atCond p)
    (s : (x ∈ᴮ y).atCond p) : (a ∈ᴮ b).atCond p :=
  le_cone.mp (bSet.mem_congr (le_cone.mpr h) (le_cone.mpr k) (le_cone.mpr s))

theorem eq_refl (x : Obj P) (p : P) : (x =ᴮ x).atCond p := by
  rw [bSet.bv_eq_refl]
  trivial

theorem truth_subst (f : Matrix α) {v w : α → Obj P} (h : (truth f v).atCond p)
    (e : ∀ i, (v i =ᴮ w i).atCond p) : (truth f w).atCond p := by
  induction f generalizing p with
  | mem i j => rw [truth] at h ⊢; exact mem_subst (e i) (e j) h
  | eq i j => rw [truth] at h ⊢; exact eq_trans (eq_trans (eq_flip (e i)) h) (e j)
  | and f g ih jh =>
    rw [truth,inf_at] at h ⊢
    exact ⟨ih h.1 e,jh h.2 e⟩
  | neg f ih =>
    rw [truth] at h ⊢
    intro q le k
    exact h q le (ih k (fun i => eq_flip ((v i =ᴮ w i).down le (e i))))
  | all i f ih =>
    simp only [truth,all_at,imp,imp_at] at h ⊢
    intro x q le hx
    have eq (j) := (v j =ᴮ w j).down le (e j)
    refine ih (h x q le (mem_subst (eq_refl x q) (eq_flip (eq i)) hx)) ?_
    rintro (_|j)
    · exact eq_refl x q
    · exact eq j

theorem all_truth (f : Matrix (Option α)) (i : α) (v : α → Obj P) :
    truth (.all i f) v =
      ⨅ j : (v i).type, (v i).bval j ⟹ truth f (Matrix.add v ((v i).func j)) := by
  rw [truth]
  refine (bSet.bounded_forall (v := v i) (ϕ := fun x => truth f (Matrix.add v x))
    (h_congr := ?_)).symm
  intro x y p h
  apply truth_subst _ h.2
  rintro (_|a)
  · exact h.1
  · exact eq_refl _ _

theorem check_value (f : Matrix α) (v : α → SmallName κ P) (p : P) :
    (truth f (interpretation ∘ v)).atCond p ↔ check f v p := by
  induction f generalizing p with
  | mem => rw [truth,check]; exact member_value _ _ _
  | eq => rw [truth,check]; exact same_value _ _ _
  | neg f ih =>
    rw [truth,check]
    exact forall_congr' fun q => imp_congr_right fun _ => not_congr (ih v q)
  | and f g ih jh =>
    rw [truth,check,inf_at]
    exact and_congr (ih _ _) (jh _ _)
  | all i f ih =>
    have eq (x : SmallName κ P) :
        Matrix.add (interpretation ∘ v) (interpretation x) =
          interpretation ∘ Matrix.add v x := by
      funext j
      cases j <;> rfl
    rw [all_truth,check,Function.comp_apply]
    cases v i
    simp only [interpretation,bSet.bval,bSet.func,all_at,imp,joint_at,
      ball,joint,eq,ih]
    rfl

end Continuum.SmallName
end
