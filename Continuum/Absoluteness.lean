module

public import Continuum.Hull

/-! # Bounded absoluteness and a witness size guard -/

@[expose] public section
namespace Continuum.Language
open Cardinal Hereditary
open Continuum.Language.Matrix

variable {α : Type} {D : ZFSet.{0} → Prop}

abbrev Rel (D : ZFSet.{0} → Prop) (x y : Subtype D) := x.val ∈ y.val
def Closed (D : ZFSet.{0} → Prop) : Prop := ∀ ⦃x y⦄, D x → y ∈ x → D y

abbrev belongs (x y : ZFSet.{0}) := x ∈ y

theorem Matrix.absolute (closed : Closed D) (p : Matrix α) (v : α → Subtype D) :
    p.eval (Rel D) v ↔ p.eval belongs (Subtype.val ∘ v) := by
  induction p with
  | mem => simp only [eval_mem]; rfl
  | eq => simp only [eval_eq, Subtype.ext_iff, Function.comp_apply]
  | neg _ ih => exact not_congr (ih v)
  | and _ _ ih jh => exact and_congr (ih v) (jh v)
  | all a p ih =>
    rw [eval_all,eval_all]
    have lift (x : Subtype D) : Subtype.val ∘ add v x = add (Subtype.val ∘ v) x.val := by
      funext i
      cases i <;> rfl
    constructor
    · intro all x hx
      let z : Subtype D := ⟨x,closed (v a).property hx⟩
      exact lift z ▸ (ih _).mp (all z hx)
    · intro all x hx
      rw [ih,lift]
      exact all _ hx

theorem closed₃ : Closed InH := fun _ _ h hx => h.mem hx
theorem closedAt (χ : Cardinal.{0}) : Closed (Height.At χ) :=
  fun _ _ h hx => Height.down h hx

namespace Existential

def inClass (p : Existential α) (v : α → Subtype D) : Prop :=
  ∃ w, p.check.eval (Rel D) (add v w)

def inV (p : Existential α) (v : α → ZFSet.{0}) : Prop :=
  ∃ w, p.check.eval belongs (add v w)

theorem inClass_iff (closed : Closed D) (p : Existential α) (v : α → Subtype D) :
    p.inClass v ↔ ∃ w, D w ∧ p.check.eval belongs (add (Subtype.val ∘ v) w) := by
  have eq (w : Subtype D) : Subtype.val ∘ add v w = add (Subtype.val ∘ v) w.val := by
    funext i
    cases i <;> rfl
  simp only [inClass, p.check.absolute closed, eq, Subtype.exists, exists_prop]

theorem upward (closed : Closed D) (p : Existential α) (v : α → Subtype D)
    (h : p.inClass v) : p.inV (Subtype.val ∘ v) := by
  obtain ⟨w,_,hw⟩ := (inClass_iff closed p v).mp h
  exact ⟨w,hw⟩

def fromSmall (p : Existential α) (c : α) : Existential α :=
  ⟨Matrix.ex none (Matrix.ex (some none) (Matrix.ex (some (some none))
    ((Matrix.trans (some none)).and
      ((Matrix.mem (some (some none)) (some none)).and
        ((Matrix.inj (some none) (some (some (some (some c)))) none).and
          (p.check.rename (fun
            | none => some (some none)
            | some a => some (some (some (some a))))))))))⟩

theorem check_small {X : Type 1} (r : X → X → Prop)
    (p : Existential α) (c : α) (v : α → X) (bag : X) :
    (p.fromSmall c).check.eval r (add v bag) ↔
      ∃ w, r w bag ∧ ∃ z, r z bag ∧ ∃ f, r f bag ∧ Checks.Trans r z ∧
        r w z ∧ Checks.Inj r z (v c) f ∧ p.check.eval r (add v w) := by
  have eq (w z f : X) : add (add (add (add v bag) w) z) f ∘ (fun
      | none => some (some none)
      | some a => some (some (some (some a)))) = add v w := by
    funext i
    cases i <;> rfl
  simp only [fromSmall,eval_ex,eval_and,eval_mem,eval_trans,eval_inj,add_some,add_none,eval_rename,eq]

theorem size_of_inj {x y f : ZFSet.{0}} (h : Checks.Inj belongs x y f) :
    x.card ≤ y.card := by
  obtain ⟨e⟩ := Checks.embedding belongs h
  exact mk_le_of_injective (((Height.enum x).toEmbedding.trans e).trans
    (Height.enum y).symm.toEmbedding).injective

theorem guarded_down (p : Existential α) (c : α) (v : α → H)
    (h : (p.fromSmall c).inV (Subtype.val ∘ v)) : p.holds v := by
  obtain ⟨bag,h⟩ := h
  obtain ⟨w,_,z,_,f,_,tr,hz,inj,yes⟩ := (check_small belongs p c _ bag).mp h
  have bound := (size_of_inj inj).trans (small (v c))
  have hw : InH w := Height.inside tr bound w (tr w hz)
  exact (inClass_iff closed₃ p v).mpr ⟨w,hw,yes⟩

theorem guarded_up (p : Existential α) (c : α) (v : α → H)
    (hc : v c = K) (h : p.holds v) : (p.fromSmall c).holds v := by
  obtain ⟨w,yes⟩ := h
  obtain ⟨z,tr,hz,hw⟩ := (Height.at_three _).mpr w.property
  rw [← succ_two] at hz
  have bound := Order.lt_succ_iff.mp hz
  let Z : H := ⟨z, Height.inside tr bound _ (fun _ h => h)⟩
  obtain ⟨f,inj⟩ := (inj_iff Z (v c)).mpr (by rw [hc, card_K]; exact bound)
  let bag : Fin 3 → H := ![w,Z,f]
  obtain ⟨b,mems⟩ := collect bag (by exact Cardinal.mk_lt_aleph0.le.trans (aleph0_le_aleph _))
  exact ⟨b,(check_small mem p c v b).mpr
    ⟨w,(mems _).mpr ⟨0,rfl⟩,Z,(mems _).mpr ⟨1,rfl⟩,f,(mems _).mpr ⟨2,rfl⟩,
      (fun x hx y hy => tr x.val hx hy),hw,inj,yes⟩⟩

def embed {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) (x : H) : Height.H χ :=
  ⟨x.val,Height.mono hχ ((Height.at_three _).mpr x.property)⟩

theorem guarded_iff {χ : Cardinal.{0}} (hχ : ℵ_ 3 ≤ χ) (p : Existential α)
    (c : α) (v : α → H) (hc : v c = K) :
    (p.fromSmall c).inClass (embed hχ ∘ v) ↔ p.holds v := by
  constructor
  · intro h
    exact guarded_down p c v (upward (closedAt χ) _ _ h)
  · intro h
    obtain ⟨w,hw,g⟩ := (inClass_iff closed₃ _ v).mp (guarded_up p c v hc h)
    exact (inClass_iff (closedAt χ) _ _).mpr ⟨w,Height.mono hχ ((Height.at_three _).mpr hw),g⟩

end Existential
end Continuum.Language
