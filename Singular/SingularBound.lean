import SingularAnswer
/-! The surrounding model language defines the limit by intersecting
the unions of all sets containing omega and closed under nextF. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Bound
open Continuum SmallName Internal Value Cardinal Fol
open Ladder (lvl)
open FiniteHeight (base)
variable {P : Type} [Preorder P] [Nonempty P] {p : P}

def iterate : bounded_formula L_ZFC 3 :=
  bd_and (mem' ω' (bd_var 0))
    (bd_all (bd_all (bd_imp (mem' (bd_var 1) (bd_var 2))
      (bd_imp (nextF 0 1) (mem' (bd_var 0) (bd_var 2))))))
def criterion : bounded_formula L_ZFC 2 :=
  bd_all (bd_imp iterate (bd_ex (bd_and (mem' (bd_var 0) (bd_var 1))
    (mem' (bd_var 2) (bd_var 0)))))
def limit : bounded_formula L_ZFC 1 :=
  let member := mem' (bd_var 0) (bd_var 1)
  bd_and (bd_all (bd_imp member criterion)) (bd_all (bd_imp criterion member))
def closed (φ : Language.PiTwo Ask Reply) : Fol.sentence L_ZFC :=
  bd_ex (bd_and limit (claim φ 0))

abbrev three (s x k : Obj P) : Translate.Env P 3 :=
  DVec.cons s (DVec.cons x (DVec.cons k DVec.nil))
abbrev five (u t s x k : Obj P) : Translate.Env P 5 :=
  DVec.cons u (DVec.cons t (three s x k))
def step (u t s x k : Obj P) := evalF (five u t s x k) (nextF 0 1)

theorem iterateEq (s x k : Obj P) :
    evalF (three s x k) iterate =
      (bSet.omega ∈ᴮ s) ⊓ ⨅ t : Obj P, ⨅ u : Obj P,
        (t ∈ᴮ s)ᶜ ⊔ ((step u t s x k)ᶜ ⊔ (u ∈ᴮ s)) := by
  unfold evalF
  rw [iterate,boolean_realize_bounded_formula_and]
  rfl

theorem critEq (x k : Obj P) :
    evalF (P := P) (DVec.cons x (DVec.cons k DVec.nil)) criterion =
      ⨅ s : Obj P, (evalF (three s x k) iterate)ᶜ ⊔
        ⨆ a : Obj P, (a ∈ᴮ s) ⊓ (x ∈ᴮ a) := by
  unfold evalF
  rw [criterion,boolean_realize_bounded_formula]
  apply iInf_congr
  intro s
  rw [boolean_realize_bounded_formula]
  erw [boolean_realize_bounded_formula_ex]
  congr 1
  apply iSup_congr
  intro a
  rw [boolean_realize_bounded_formula_and]
  rfl

theorem stepEq (levels : FiniteLevels P) (u s x k : Obj P) (n : ℕ) :
    step u (lvl P n) s x k = u =ᴮ lvl P (n+1) := by
  rw [step,nextF_of (levels.successor (base n) (aleph0_le_aleph _)) _ _ _ rfl,
    FiniteHeight.succ]
  rfl


theorem stepSubst {u t v s x k : Obj P}
    (e : (t =ᴮ v).atCond p) (h : (step u t s x k).atCond p) : (step u v s x k).atCond p := by
  apply (boolean_realize_bounded_formula_congr (S := _root_.V (Value P))
      ⟨u⟩ (five u t s x k) (five u v s x k) (nextF 0 1) DVec.nil) p
  refine ⟨(all_at ..).mpr ?_,h⟩
  intro i
  fin_cases i
  · exact eq_refl u _
  · exact e
  · exact eq_refl s _
  · exact eq_refl x _
  · exact eq_refl k _

theorem canonical (levels : FiniteLevels P) (x k : Obj P) (p : P) :
    (evalF (three (family (lvl P)) x k) iterate).atCond p := by
  rw [iterateEq,inf_at,all_at]
  constructor
  · have z : (bSet.omega =ᴮ lvl P 0).atCond p := by
      rw [lvl,FiniteHeight.base0]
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

theorem includes (levels : FiniteLevels P) {s x k : Obj P}
    (h : (evalF (three s x k) iterate).atCond p) (n : ℕ) : (lvl P n ∈ᴮ s).atCond p := by
  rw [iterateEq,inf_at,all_at] at h
  induction n with
  | zero =>
    rw [lvl,FiniteHeight.base0]
    exact mem_subst (omega_is_ground _) (eq_refl _ _) h.1
  | succ n ih =>
    have u := (imp_at ..).mp ((all_at ..).mp (h.2 (lvl P n)) (lvl P (n+1))) p le_rfl ih
    apply (imp_at ..).mp u p le_rfl
    rw [stepEq levels]
    exact eq_refl _ _

theorem identify (levels : FiniteLevels P) (x k : Obj P) :
    evalF (P := P) (DVec.cons x (DVec.cons k DVec.nil)) criterion =
      (x ∈ᴮ ground P K.ord) := by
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
    have lt : (base n).ord < K.ord :=
      ord_lt_ord.mpr (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n))
    exact ⟨v,j.trans d,ground_transitive K.ord v _ _ v le_rfl (mem_lt lt v)
      (mem_subst (eq_refl _ _) y (Value.down _ j e))⟩
  · intro h s
    apply (imp_at ..).mpr
    intro q l m
    apply (some_at ..).mpr
    intro r d
    obtain ⟨u,j,b,t,e⟩ := (mem_ground ..).mp h r (d.trans l)
    obtain ⟨n,hi⟩ := SingularProduct.cofinal _ (lt_ord.mp t)
    exact ⟨u,j,lvl P (2*n+2),Value.down _ (j.trans d) (includes levels m _),
      mem_subst (eq_flip e) (eq_refl _ _) (mem_lt (lt_ord.mpr hi) u)⟩

theorem limitEq (levels : FiniteLevels P) (k : Obj P) :
    evalF (P := P) (DVec.cons k DVec.nil) limit = k =ᴮ ground P K.ord := by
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

theorem closedEq (levels : FiniteLevels P) (cap : Collects K P)
    (φ : Language.PiTwo Ask Reply) :
    boolean_realize_sentence (_root_.V (Value P)) (closed φ) =
      truth φ.relative (fun _ => SmallName.domain K P) := by
  unfold closed
  change evalF (P := P) DVec.nil _ = _
  rw [Internal.select _ (ground P K.ord) _ _ (limitEq levels)]
  exact claim_eq (aleph0_le_aleph _) cap _ _ rfl φ

end Singular.Bound
end
