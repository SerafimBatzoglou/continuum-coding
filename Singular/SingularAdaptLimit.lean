import SingularAdaptCardinals
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open Singular.Wide.First (band bandSing bandCof baseLt step stepLt nextStep zeroStep reaches)
open StationaryName
open Diagram (O)
variable {n m : ℕ}

open SmallName Internal Fol
open Singular.Bound (iterateEq iterate stepSubst three criterion critEq limit)

variable [Nonempty P]
abbrev lvl (P : Type) [Preorder P] [Nonempty P] (n : ℕ) := ground P (level n).ord

theorem stepEq (levels : Bounds top P) (u s x k : Obj P) (n : ℕ) :
    Bound.step u (lvl P n) s x k = u =ᴮ lvl P (n+1) :=
  nextF_of (levels.inside n) _ _ _ rfl

theorem canonical (levels : Bounds top P) (x k : Obj P) (p : P) :
    (evalF (three (family (lvl P)) x k) iterate).atCond p := by
  rw [iterateEq,inf_at,all_at]
  constructor
  · have z : (bSet.omega =ᴮ lvl P 0).atCond p := by
      rw [lvl,level]
      exact omega_is_ground _
    exact mem_subst (eq_flip z) (eq_refl _ _) (family_entry (lvl P) 0 p)
  intro t
  apply (all_at ..).mpr
  intro u
  apply (imp_at ..).mpr
  intro q _ m
  apply (imp_at ..).mpr
  intro r l h
  apply Value.regular
  intro v d
  obtain ⟨w,j,n,e⟩ := (family_mem ..).mp m v (d.trans l)
  have g := stepSubst e (Value.down _ (j.trans d) h)
  rw [stepEq levels] at g
  exact ⟨w,j,mem_subst (eq_flip g) (eq_refl _ _) (family_entry (lvl P) _ w)⟩

theorem includes (levels : Bounds top P) {s x k : Obj P}
    (h : (evalF (three s x k) iterate).atCond p) (n : ℕ) : (lvl P n ∈ᴮ s).atCond p := by
  rw [iterateEq,inf_at,all_at] at h
  induction n with
  | zero =>
    rw [lvl,level]
    exact mem_subst (omega_is_ground _) (eq_refl _ _) h.1
  | succ n ih =>
    have u := (imp_at ..).mp ((all_at ..).mp (h.2 (lvl P n)) (lvl P (n+1))) p le_rfl ih
    apply (imp_at ..).mp u p le_rfl
    rw [stepEq levels]
    exact eq_refl _ _

theorem identify (levels : Bounds top P) (x k : Obj P) :
    evalF (P := P) (DVec.cons x (DVec.cons k DVec.nil)) criterion =
      (x ∈ᴮ ground P top.ord) := by
  rw [critEq]
  apply Value.ext
  intro p
  rw [all_at]
  constructor
  · intro h
    have b := (imp_at ..).mp (h (family (lvl P))) p le_rfl (canonical levels x k p)
    apply Value.regular
    intro q l
    obtain ⟨r,d,a,m,e⟩ := (some_at ..).mp b q l
    obtain ⟨v,j,n,y⟩ := (family_mem ..).mp m r le_rfl
    have lt : (level n).ord < top.ord :=
      ord_lt_ord.mpr (short n)
    exact ⟨v,j.trans d,ground_transitive top.ord v _ _ v le_rfl (mem_lt lt v)
      (mem_subst (eq_refl _ _) y (Value.down _ j e))⟩
  · intro h s
    apply (imp_at ..).mpr
    intro q l m
    apply (some_at ..).mpr
    intro r d
    obtain ⟨u,j,b,t,e⟩ := (mem_ground ..).mp h r (d.trans l)
    obtain ⟨n,hi⟩ := cofinal (lt_ord.mp t)
    exact ⟨u,j,lvl P n,Value.down _ (j.trans d) (includes levels m _),
      mem_subst (eq_flip e) (eq_refl _ _) (mem_lt (lt_ord.mpr hi) u)⟩

theorem limitEq (levels : Bounds top P) (k : Obj P) :
    evalF (P := P) (DVec.cons k DVec.nil) limit = k =ᴮ ground P top.ord := by
  unfold evalF
  rw [limit,boolean_realize_bounded_formula_and,bSet.eq_iff_subset_subset,
    bSet.subset_unfold',bSet.subset_unfold']
  congr 1
  · rw [boolean_realize_bounded_formula]
    apply iInf_congr
    intro x
    rw [boolean_realize_bounded_formula]
    exact congrArg (fun a => (x ∈ᴮ k) ⟹ a) (identify levels x k)
  · rw [boolean_realize_bounded_formula]
    apply iInf_congr
    intro x
    rw [boolean_realize_bounded_formula]
    exact congrArg (fun a => a ⟹ (x ∈ᴮ k)) (identify levels x k)


theorem close_eq (h : Bounds top P) (φ : Language.PiTwo Sentence.Quiz Sentence.Out) :
    boolean_realize_sentence (_root_.V (Value P)) (Sentence.close φ) =
      truth φ.relative (fun _ => SmallName.domain top P) := by
  let a := ground P top.ord
  let d := SmallName.domain top P
  have w : ∀ x, Internal.small x a = x ∈ᴮ d :=
    adjusted_size infTop le_rfl h.cap (fun _ => identityHits P)
  unfold Sentence.close
  change evalF (P := P) DVec.nil _ = _
  rw [Internal.select _ a _ _ (limitEq h),claim]
  erw [Internal.select _ d _ _ (domain_by a d w)]
  exact Translate.encode_eq _ _ _

end Singular.Signal.Adapt
end
