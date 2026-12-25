import Continuum.MatrixPair
import Continuum.InternalSize

/-! # The actual transitivity, injection, and witness guard syntax -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Value Language bSet Internal

variable {P : Type} [Preorder P] [Nonempty P] {α : Type}

theorem truth_trans (v : α → Obj P) (z : α) :
    truth (Language.Matrix.trans z) v = transitive (v z) := by
  apply Value.ext
  intro p
  simp only [Language.Matrix.trans,Language.Matrix.subset,truth,Language.Matrix.add,imp,
    transitive,all_at,imp_at,inf_at,and_imp]
  constructor
  · exact fun h x y q l a b => h x q l a y q le_rfl b
  · exact fun h x q l a y r k b => h x y r (k.trans l) (Value.down _ k a) b

theorem truth_inj (v : α → Obj P) (x k f : α) :
    truth (Language.Matrix.inj x k f) v =
      total (v x) (v f) (v k) ⊓ functional (v x) (v f) (v k) := by
  apply Value.ext
  intro p
  simp only [Language.Matrix.inj,truth,truth_exists,truth_link,truth_imp,Language.Matrix.add,
    total,functional,distinct,imp,inf_at,all_at,imp_at,and_imp]
  apply and_congr_right
  intro _
  constructor
  · intro h a b i q l ik r d ax bx ai bi
    exact h i q l ik a r d ax b r le_rfl bx r le_rfl ai r le_rfl bi
  · intro h i q l ik a r d ax b s e bx t u ai w m bi
    exact h a b i q l ik w (m.trans (u.trans (e.trans d)))
      (Value.down _ (m.trans (u.trans e)) ax) (Value.down _ (m.trans u) bx)
      (Value.down _ m ai) bi

def guard (v : α → Obj P) (c : α) (φ : Existential α) (w z f : Obj P) :=
  transitive z ⊓ (w ∈ᴮ z ⊓ ((total z f (v c) ⊓ functional z f (v c)) ⊓
    truth φ.check (Language.Matrix.add v w)))

theorem truth_guard (v : α → Obj P) (c : α) (φ : Existential α) (bag : Obj P) :
    truth (φ.fromSmall c).check (Language.Matrix.add v bag) =
      ⨆ w : Obj P, w ∈ᴮ bag ⊓ ⨆ z : Obj P, z ∈ᴮ bag ⊓
        ⨆ f : Obj P, f ∈ᴮ bag ⊓ guard v c φ w z f := by
  unfold Existential.fromSmall
  rw [truth_exists]
  apply iSup_congr
  intro w
  rw [truth_exists]
  congr 1
  apply iSup_congr
  intro z
  rw [truth_exists]
  congr 1
  apply iSup_congr
  intro f
  rw [truth,truth_trans,truth,truth,truth,truth_inj,truth_rename]
  have eq : Language.Matrix.add (Language.Matrix.add (Language.Matrix.add
      (Language.Matrix.add v bag) w) z) f ∘ (fun
        | none => some (some none)
        | some a => some (some (some (some a)))) = Language.Matrix.add v w := by
    funext u
    cases u <;> rfl
  erw [eq]
  rfl

end Continuum.SmallName
end
