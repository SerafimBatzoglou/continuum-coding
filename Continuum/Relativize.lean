module

public import Continuum.HereditaryOrder
public import Continuum.UnifiedData

/-! # Relativizing the entire closed Π₂ sentence to a transitive set -/

@[expose] public section
namespace Continuum.Language
open Continuum.Language.Matrix

variable {α U E : Type} [Fintype U] [Fintype E]

/-- Translate a whole finite block into successive membership-bounded
quantifiers. The choice of numbering has no effect on satisfaction. -/
def Matrix.block {X : Type} {n : ℕ} (e : X ≃ Fin n) (b : α)
    (p : Matrix (α ⊕ X)) : Matrix α :=
  vec b (p.rename (Sum.map id e))

theorem Matrix.block_eval {X : Type} {n : ℕ} (e : X ≃ Fin n) (b : α)
    (p : Matrix (α ⊕ X)) (v : α → ZFSet.{0}) :
    (block e b p).eval belongs v ↔
      ∃ f : X → ZFSet.{0}, (∀ i, f i ∈ v b) ∧ p.eval belongs (Sum.elim v f) := by
  rw [block,eval_vec]
  have eq (f : Fin n → ZFSet.{0}) :
      Sum.elim v f ∘ Sum.map id e = Sum.elim v (f ∘ e) := by
    funext i
    cases i <;> rfl
  simp only [eval_rename,eq]
  constructor
  · exact fun ⟨f,h,g⟩ => ⟨f ∘ e,fun i => h _,g⟩
  · rintro ⟨f,h,g⟩
    refine ⟨f ∘ e.symm,fun i => h _,?_⟩
    simpa [Function.comp_assoc] using g

namespace PiTwo

def layout : U ⊕ E → (Unit ⊕ U) ⊕ E :=
  Sum.map Sum.inr id

noncomputable def relative (p : PiTwo U E) : Matrix Unit :=
  (block (Fintype.equivFin U) ()
    (block (Fintype.equivFin E) (Sum.inl ()) (p.body.rename layout)).neg).neg

theorem relative_eval (p : PiTwo U E) (H : ZFSet.{0}) :
    p.relative.eval belongs (fun _ => H) ↔
      ∀ x : U → ZFSet.{0}, (∀ i, x i ∈ H) → ∃ y : E → ZFSet.{0}, (∀ j, y j ∈ H) ∧
        p.body.eval belongs (Sum.elim x y) := by
  have env (x : U → ZFSet.{0}) (y : E → ZFSet.{0}) :
      Sum.elim (Sum.elim (fun _ : Unit => H) x) y ∘ layout = Sum.elim x y := by
    funext i
    cases i <;> rfl
  simp only [relative,eval_neg,block_eval,eval_rename,env]
  rw [not_exists]
  exact forall_congr' fun x => not_and.trans (imp_congr_right fun _ => not_not)

theorem relative_iff (p : PiTwo U E) {D : ZFSet.{0} → Prop}
    (cl : Closed D) (H : ZFSet.{0}) (mem : ∀ x, x ∈ H ↔ D x) :
    p.relative.eval belongs (fun _ => H) ↔ p.holds (Rel D) := by
  have abs (x : U → Subtype D) (y : E → Subtype D) :
      p.body.eval (Rel D) (Sum.elim x y) ↔
        p.body.eval belongs (Sum.elim (Subtype.val ∘ x) (Subtype.val ∘ y)) := by
    rw [Matrix.absolute cl]
    have eq : Subtype.val ∘ Sum.elim x y =
        Sum.elim (Subtype.val ∘ x) (Subtype.val ∘ y) := by
      funext i
      cases i <;> rfl
    rw [eq]
  rw [relative_eval]
  constructor
  · intro g x
    obtain ⟨y,hy,ok⟩ := g (Subtype.val ∘ x) (fun i => (mem _).mpr (x i).property)
    let b := fun j => (⟨y j,(mem _).mp (hy j)⟩ : Subtype D)
    exact ⟨b,(abs x b).mpr ok⟩
  · intro g x hx
    let a := fun i => (⟨x i,(mem _).mp (hx i)⟩ : Subtype D)
    obtain ⟨y,ok⟩ := g a
    exact ⟨Subtype.val ∘ y,fun j => (mem _).mpr (y j).property,(abs a y).mp ok⟩

end PiTwo
end Continuum.Language
