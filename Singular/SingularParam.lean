import SingularWideJoint
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Param
open Continuum SmallName Internal Language Value Cardinal Godel
open Language.Matrix (block)
variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
    {U E : Type} [Fintype U] [Fintype E]

structure Formula (U E : Type) [Fintype U] [Fintype E] where
  body : Language.Matrix ((Unit ⊕ U) ⊕ E)
def Formula.holds {D : Type 1} (φ : Formula U E) (r : D → D → Prop) (k : D) :=
  ∀ x : U → D, ∃ y : E → D, φ.body.eval r (Sum.elim (Sum.elim (fun _ => k) x) y)

def layout : (Unit ⊕ U) ⊕ E → (Bool ⊕ U) ⊕ E :=
  Sum.map (Sum.map (fun _ => true) id) id
def Formula.relative (φ : Formula U E) : Language.Matrix Bool :=
  (block (Fintype.equivFin U) false
    (block (Fintype.equivFin E) (Sum.inl false) (φ.body.rename layout)).neg).neg

def pair {D : Type 1} (h k : D) (b : Bool) := if b then k else h

theorem relativeTruth {I : Type} (a : I → Obj P) (k : Obj P) (φ : Formula U E) :
    truth φ.relative (pair (family a) k) =
      ⨅ x : U → I, ⨆ y : E → I,
        truth φ.body (Sum.elim (Sum.elim (fun _ => k) (a ∘ x)) (a ∘ y)) := by
  let v := pair (family a) k
  rw [Formula.relative,truth,truth_block _ false _ v a rfl,compl_iSup]
  apply iInf_congr
  intro x
  rw [truth,compl_compl,truth_block _ (Sum.inl false) _ (Sum.elim v (a ∘ x)) a rfl]
  apply iSup_congr
  intro y
  rw [truth_rename]
  congr 1
  funext i
  rcases i with (_|_)|_ <;> rfl

def Answered (κ : Cardinal.{0}) (k : Obj P) (φ : Formula U E) :=
  ∀ x : U → Candidates κ P, ∀ p : P, ∃ r ≤ p, ∃ y : E → Candidates κ P,
    (truth φ.body (Sum.elim (Sum.elim (fun _ => k) (Subtype.val ∘ x)) (Subtype.val ∘ y))).atCond r

theorem relative {φ : Formula U E} {k : Obj P}
    (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (h : Answered κ k φ) :
    truth φ.relative (pair (SmallName.domain κ P) k) = ⊤ := by
  rw [SmallName.domain,relativeTruth]
  apply top_unique
  intro p _
  apply (all_at ..).mpr
  intro a
  apply (some_at ..).mpr
  intro q _
  let x : U → Candidates κ P := fun i => ⟨_,subtree inf (a i).name⟩
  obtain ⟨r,l,y,g⟩ := h x q
  obtain ⟨v,b,t,e⟩ := Transfer.trees inf cap y r
  refine ⟨v,b.trans l,t,truth_subst _ (Value.down _ b g) ?_⟩
  rintro ((_ | _) | i)
  · exact eq_refl _ _
  · exact eq_refl _ _
  · exact e i

open Fol
def Formula.claim (φ : Formula U E) : bounded_formula L_ZFC 1 :=
  bd_ex (bd_and (isDomain 0 1) (Translate.encode φ.relative (fun b => if b then 1 else 0)))

def Formula.boolean (φ : Formula U E) (k : Obj P) :=
  boolean_realize_bounded_formula (S := _root_.V (Value P))
    (DVec.cons k DVec.nil) φ.claim DVec.nil

theorem claimEq (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (φ : Formula U E) :
    φ.boolean (ground P κ.ord) =
      truth φ.relative (pair (SmallName.domain κ P) (ground P κ.ord)) := by
  let k := ground P κ.ord
  let v : Translate.Env P 1 := DVec.cons k DVec.nil
  have step (h : Obj P) :
      boolean_realize_bounded_formula (S := _root_.V (Value P)) (DVec.cons h v)
        (bd_and (isDomain 0 1)
          (Translate.encode φ.relative (fun b => if b then 1 else 0))) DVec.nil =
      (h =ᴮ SmallName.domain κ P) ⊓ truth φ.relative (pair h k) := by
    rw [boolean_realize_bounded_formula_and]
    erw [isDomain_eq inf cap (DVec.cons h v) 0 1 rfl,Translate.encode_eq]
    congr 2
    funext i
    cases i <;> rfl
  rw [Formula.boolean,Formula.claim,boolean_realize_bounded_formula_ex,V_exists]
  refine Eq.trans (iSup_congr step) ?_
  apply le_antisymm
  · refine iSup_le fun h r hr => ?_
    apply truth_subst φ.relative hr.2
    rintro (_|_)
    · exact hr.1
    · exact eq_refl _ _
  · refine le_iSup_of_le (SmallName.domain κ P) ?_
    rw [bSet.bv_eq_refl,top_inf_eq]

end Singular.Wide.Param
end
