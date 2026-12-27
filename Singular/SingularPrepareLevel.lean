import SingularPrepareValue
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

def levelF : ℕ → {n : ℕ} → Fin n → bounded_formula L_ZFC n
  | 0, _, i => bd_equal (bd_var i) ω'
  | j+1, _, i => bd_ex (bd_and (levelF j 0) (next i.succ 0))

theorem Rungs.truth {j : ℕ} (r : Rungs p j ν) (v : Translate.Env P n) (i : Fin n)
    (h : get v i = ground P ν.ord) : (evalF v (levelF j i)).atCond p := by
  induction j generalizing ν n with
  | zero =>
    rw [Rungs] at r
    subst ν
    rw [levelF]
    change (get v i =ᴮ bSet.omega).atCond p
    rw [h,ord_aleph0]
    exact eq_flip (First.omegaEq _)
  | succ j ih =>
    obtain ⟨b,t,g⟩ := r
    unfold evalF
    rw [levelF,boolean_realize_bounded_formula_ex,V_exists]
    apply (some_at ..).mpr
    intro q l
    refine ⟨q,le_rfl,ground P b.ord,?_⟩
    rw [boolean_realize_bounded_formula_and]
    let w := DVec.cons (ground P b.ord) v
    refine ⟨Value.down _ l (ih t w 0 rfl),?_⟩
    change (evalF w (next i.succ 0)).atCond q
    erw [nextEval]
    change (value (get v i) (ground P b.ord)).atCond q
    rw [h]
    exact (g.down l).truth t.info.1

def Level (P : Type) [Preorder P] [Nonempty P] (j : ℕ) (ν : Cardinal.{0}) :=
  evalF (P := P) (DVec.cons (ground P ν.ord) DVec.nil) (levelF j 0) = ⊤

theorem level {j : ℕ} (r : ∀ p : P, Rungs p j ν) : Level P j ν := by
  apply Value.ext
  intro p
  exact ⟨fun _ => trivial,fun _ => (r p).truth _ _ rfl⟩

end Singular.Wide.Prepare
end
