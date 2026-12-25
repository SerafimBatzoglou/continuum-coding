import Continuum.BooleanBlocks
import Continuum.NameTrees
import Continuum.Translate
import Continuum.CohenLimit
import Flypitch4.Zfc

/-! # The first-order satisfaction test in the Boolean model and the Cohen transfer theorem -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]

variable {U E : Type} [Fintype U] [Fintype E]

theorem relative_truth {I : Type} (a : I → Obj P) (φ : PiTwo U E) :
    truth φ.relative (fun _ => family a) =
      ⨅ x : U → I, ⨆ y : E → I, truth φ.body (Sum.elim (a ∘ x) (a ∘ y)) := by
  let v := fun _ : Unit => family a
  rw [PiTwo.relative,truth,truth_block _ () _ v a rfl,compl_iSup]
  apply iInf_congr
  intro x
  rw [truth,compl_compl,truth_block _ (Sum.inl ()) _ (Sum.elim v (a ∘ x)) a rfl]
  apply iSup_congr
  intro y
  rw [truth_rename]
  congr 1
  funext i
  cases i <;> rfl

def domain (κ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] : Obj P :=
  family (fun t : Tree κ P => t.name.interpretation)

theorem domain_iff (κ : Cardinal.{0}) (p : P) (φ : PiTwo U E) :
    (truth φ.relative (fun _ => domain κ P)).atCond p ↔ forces κ p φ := by
  rw [domain,relative_truth,Value.all_at,trees_iff]
  apply forall_congr'
  intro x
  rw [Value.some_at]
  have eq (y : E → Tree κ P) :
      Sum.elim ((fun t : Tree κ P => t.name.interpretation) ∘ x)
          ((fun t : Tree κ P => t.name.interpretation) ∘ y) =
        interpretation ∘ Sum.elim (Tree.name ∘ x) (Tree.name ∘ y) := by
    funext i
    cases i <;> rfl
  simp only [eq,check_value]

def assertion (φ : PiTwo U E) : Fol.bounded_formula L_ZFC 1 :=
  Translate.encode φ.relative (fun _ => 0)

def inModel (κ : Cardinal.{0}) (p : P) (φ : PiTwo U E) :=
  cone p ≤ Fol.boolean_realize_bounded_formula
    (S := _root_.V (Value P)) (DVec.cons (domain κ P) DVec.nil)
    (assertion φ) DVec.nil

theorem model_iff (κ : Cardinal.{0}) (p : P) (φ : PiTwo U E) :
    inModel κ p φ ↔ forces κ p φ := by
  unfold inModel assertion
  erw [Translate.encode_eq]
  exact le_cone.trans (domain_iff κ p φ)

theorem model_transfer {I J : Type} (inf : ℵ₀ ≤ κ) (large : κ ≤ #I) (e : I ↪ J)
    {p : Cohen.AddReals I} (φ : PiTwo U E) (h : inModel κ p φ) :
    inModel κ (Cohen.push (e.prodMap (Function.Embedding.refl ℕ)) p) φ :=
  (model_iff κ _ φ).mpr (add_reals inf large e ((model_iff κ _ φ).mp h))

end Continuum.SmallName
end
