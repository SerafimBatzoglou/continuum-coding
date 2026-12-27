import SingularPrepareRungs
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Prepare
open Continuum Cardinal Set Value Preparation Batch
open SingularProduct (Through RegularIn)
open SingularProduct.Moving.Bound (Possible Hit)
local notation "Ix" => Continuum.Index
variable {P I J Y : Type} [Preorder P] {p q : P}
    {ν Δ μ : Cardinal.{0}} {α β : Ordinal.{0}}


open SingularProduct.Moving.Bound
variable {R : J → Y → Prop}

open Fol SmallName Internal Language
open FiniteHeight.Template.Boolean (inj inj_subst inj_witness)
variable [Nonempty P] {n : ℕ} {x y : Obj P}

def cmpF (i k : Fin n) : bounded_formula L_ZFC n :=
  bd_ex (Translate.encode (Language.Matrix.inj (some false) (some true) none)
    (fun a => match a with
      | none => 0
      | some false => i.succ
      | some true => k.succ))

def next (i k : Fin n) : bounded_formula L_ZFC n :=
  bd_and (ordinalF i) (bd_and (bd_not (cmpF i k))
    (bd_all (bd_imp (mem' (bd_var 0) (bd_var i.succ)) (cmpF 0 k.succ))))

def embeds (x y : Obj P) := ⨆ f, inj x y f

def value (x y : Obj P) :=
  ordinalValue x ⊓ ((embeds x y)ᶜ ⊓ (⨅ z : Obj P, (z ∈ᴮ x)ᶜ ⊔ embeds z y))

theorem cmpEval (v : Translate.Env P n) (i k : Fin n) :
    evalF v (cmpF i k) = embeds (get v i) (get v k) := by
  unfold evalF
  rw [cmpF,boolean_realize_bounded_formula_ex,V_exists]
  apply iSup_congr
  intro f
  erw [Translate.encode_eq,truth_inj]
  rfl

theorem nextEval (v : Translate.Env P n) (i k : Fin n) :
    evalF v (next i k) = value (get v i) (get v k) := by
  have a := ordinalF_eq v i
  have b := cmpEval v i k
  unfold evalF at a b ⊢
  rw [next,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_not,a,b]
  refine congrArg₂ (· ⊓ ·) rfl (congrArg₂ (· ⊓ ·) rfl ?_)
  rw [boolean_realize_bounded_formula]
  apply iInf_congr
  intro y
  rw [boolean_realize_bounded_formula]
  exact congrArg (fun t : Value P => (y ∈ᴮ get v i)ᶜ ⊔ t) (cmpEval (DVec.cons y v) 0 k.succ)

theorem Next.truth (inf : ℵ₀ ≤ ν) (h : Next ν μ p) :
    (value (ground P μ.ord) (ground P ν.ord)).atCond p := by
  refine ⟨(Internal.ordinal_iff ..).mpr (ground_ord _ _),?_,?_⟩
  · intro q k b
    obtain ⟨r,d,f,g⟩ := (some_at ..).mp b q le_rfl
    have pos : 0 < μ.ord := by
      rw [← ord_zero]
      exact ord_lt_ord.mpr (aleph0_pos.trans_le (inf.trans h.lt.le))
    exact h.stop r (d.trans k) (First.ontoOfInj pos g)
  apply (all_at ..).mpr
  intro z
  apply (imp_at ..).mpr
  intro q k m
  apply (some_at ..).mpr
  intro t l
  obtain ⟨r,d,γ,a,e⟩ := (mem_ground ..).mp m t l
  have ex : ∃ f, (inj (ground P γ) (ground P ν.ord) f).atCond p := by
    by_cases b : γ = 0
    · obtain ⟨f,_,v⟩ := inj_witness (a := γ) inf (by rw [b,Ordinal.card_zero]; exact zero_le) p
      exact ⟨f,v⟩
    obtain ⟨f,v⟩ := First.injectName (inf.trans h.lt.le) h.lt.le
      (lt_ord.mp a).le (h.lower _ (pos_of_ne_zero b) a)
    exact ⟨f.val,v⟩
  obtain ⟨f,v⟩ := ex
  exact ⟨r,d,f,inj_subst (eq_flip e) (eq_refl _ _) (Value.down _ (d.trans (l.trans k)) v)⟩

end Singular.Wide.Prepare
end
