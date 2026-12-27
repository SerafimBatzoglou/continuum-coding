import SingularTraceExists
import SingularSentence
/-! Small witnesses for the concrete hierarchy by reflection of one matrix.
    Works at arbitrary infinite predecessor, including singulars. -/
namespace Singular.Godel
open Continuum Continuum.Language Matrix Cardinal
variable {α : Type} {κ : Cardinal.{0}}

def coversM (a x w : α) :=
  let u := fun j : α => some (some (some j))
  Matrix.ex w (Matrix.ex (some w) (Matrix.ex (some (some w))
    ((checkM (u a) (some (some none)) (some none) none).and
      (Matrix.mem (u x) (some none)))))

theorem coversEval (a x w : α) (s : α → Z) :
    (coversM a x w).eval belongs s ↔
    ∃ b ∈ s w, ∃ M ∈ s w, ∃ t ∈ s w,
      (b.IsOrdinal ∧ ∃ U ∈ t, ∃ F ∈ t, Trace U (s a) F b M) ∧ s x ∈ M := by
  simp only [coversM,eval_ex,eval_and,checkEval,eval_mem,add_some,add_none,belongs]

def coverTest : Matrix (Bool ⊕ Unit) :=
  coversM (.inl false) (.inl true) (.inr ())

def duoArgs {X : Type 1} (A x : X) : Bool → X
  | false => A
  | true => x

theorem cover_ambient (A x : Z) :
    (∃ v, coverTest.eval belongs (Sum.elim (duoArgs A x) v)) ↔ ClassOf A x := by
  simp only [coverTest,coversEval,Sum.elim_inl,Sum.elim_inr,duoArgs]
  constructor
  · rintro ⟨_,b,_,M,_,_,_,⟨o,_,_,_,_,h⟩,k⟩
    exact ⟨b,o,stageUnique h o ▸ k⟩
  · rintro ⟨b,o,h⟩
    obtain ⟨t,r⟩ := (certificate A b (stage A b)).mpr ⟨o,rfl⟩
    exact ⟨fun _ => {b,stage A b,t},b,by simp,stage A b,by simp,t,by simp,r,h⟩

theorem smallWitness {U E : Type} [Fintype U] [Fintype E] (inf : ℵ₀ ≤ κ)
    (p : Matrix (U ⊕ E)) (u : U → Height.H (Order.succ κ)) :
    (∃ w, p.eval (Rel (Height.At (Order.succ κ))) (Sum.elim u w)) ↔
    ∃ v, p.eval belongs (Sum.elim (Subtype.val ∘ u) v) := by
  constructor
  · rintro ⟨w,h⟩
    have g := (p.absolute (closedAt _) _).mp h
    have eq : Subtype.val ∘ Sum.elim u w = Sum.elim (Subtype.val ∘ u) (Subtype.val ∘ w) := by
      funext i
      cases i <;> rfl
    exact ⟨_,eq ▸ g⟩
  · rintro ⟨v,h⟩
    exact SingularHull.shrink inf p u v h

theorem condensation (inf : ℵ₀ ≤ κ) (A x : Height.H (Order.succ κ)) :
    (∃ w, (coversM (Sum.inl false) (Sum.inl true) (Sum.inr ())).eval
      (Rel (Height.At (Order.succ κ))) (Sum.elim (duoArgs A x) (fun _ => w))) ↔
    ClassOf A.val x.val := by
  have eq : Subtype.val ∘ duoArgs A x = duoArgs A.val x.val := by funext i; cases i <;> rfl
  have h := smallWitness inf coverTest (duoArgs A x)
  rw [eq,cover_ambient] at h
  exact Iff.trans ⟨fun ⟨w,v⟩ => ⟨fun _ => w,v⟩,fun ⟨w,v⟩ => ⟨w (),v⟩⟩ h

theorem atSingular (A x : V) :
    (∃ w, (coversM Slot.k Slot.x Slot.w).eval mem (slots A x x w)) ↔
      ClassOf A.val x.val := by
  have general (D : Z → Prop) (cl : Closed D) (a x : Subtype D) (w : Subtype D) :
      (coversM Slot.k Slot.x Slot.w).eval (Rel D) (slots a x x w) ↔
      coverTest.eval (Rel D) (Sum.elim (duoArgs a x) (fun _ => w)) := by
    rw [Matrix.absolute cl,Matrix.absolute cl]
    simp only [coverTest,coversEval,Function.comp_apply,slots,Sum.elim_inl,Sum.elim_inr,duoArgs]
  have aux (D : Z → Prop) (e : D = Height.At (Order.succ K)) (a x : Subtype D) :
      (∃ w, coverTest.eval (Rel D) (Sum.elim (duoArgs a x) (fun _ => w))) ↔ ClassOf a.val x.val := by
    subst D
    exact condensation (aleph0_le_aleph _) _ _
  exact (exists_congr (general Inside closed A x)).trans (aux Inside height A x)
end Singular.Godel
