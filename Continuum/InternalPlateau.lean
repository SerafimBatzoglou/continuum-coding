import Continuum.SetPower
import Continuum.MatrixValues

/-! # The power equalities as closed sentences in the Boolean model -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum
open Cardinal Value Preparation FiniteHeight

namespace SmallName.Internal
open Fol bSet

/-- The internal cardinal comparison in both directions between
the power set of aleph j and aleph n. No ground ordinal parameters. -/
def powerEq (j n : ℕ) : sentence L_ZFC :=
  bd_ex (bd_and (level j 0)
    (bd_ex (bd_and (level n 0)
      (bd_ex (bd_and (bd_equal (bd_var 0) (Powerset (bd_var 2)))
        (bd_and (injects 0 1) (injects 1 0)))))))

variable {P : Type} [Preorder P] [Nonempty P]

theorem powerEq_by (j n : ℕ) {κ μ : Cardinal.{0}}
    (a : ∀ y, evalF (P := P) (DVec.cons y DVec.nil) (level j 0) = y =ᴮ ground P κ.ord)
    (b : ∀ y, evalF (P := P) (DVec.cons y (DVec.cons (ground P κ.ord) DVec.nil))
      (level n 0) = y =ᴮ ground P μ.ord) :
    boolean_realize_sentence (_root_.V (Value P)) (powerEq j n) =
      compare (bv_powerset (ground P κ.ord)) (ground P μ.ord) ⊓
      compare (ground P μ.ord) (bv_powerset (ground P κ.ord)) := by
  unfold powerEq
  change evalF (P := P) DVec.nil _ = _
  rw [select _ (ground P κ.ord) _ _ a]
  rw [select _ (ground P μ.ord) _ _ b]
  rw [select _ (bv_powerset (ground P κ.ord)) _ _ (fun _ => rfl)]
  unfold evalF
  rw [boolean_realize_bounded_formula_and]
  let v : Translate.Env P 3 := DVec.cons (bv_powerset (ground P κ.ord))
    (DVec.cons (ground P μ.ord) (DVec.cons (ground P κ.ord) DVec.nil))
  exact congrArg₂ (· ⊓ ·) (injects_eq v 0 1) (injects_eq v 1 0)

theorem powerEq_value (ccc : CCC P) (j n : ℕ) :
    boolean_realize_sentence (_root_.V (Value P)) (powerEq j n) =
      compare (bv_powerset (ground P (base j).ord)) (ground P (base n).ord) ⊓
      compare (ground P (base n).ord) (bv_powerset (ground P (base j).ord)) :=
  powerEq_by j n (fun y => level_eq ccc (DVec.cons y DVec.nil) 0 j)
    (fun y => level_eq ccc (DVec.cons y (DVec.cons (ground P (base j).ord) DVec.nil)) 0 n)

end SmallName.Internal

theorem Preparation.Enumerates.smaller {P : Type} [Preorder P]
    {μ κ ν : Cardinal.{0}} (h : Enumerates P μ κ) (le : ν ≤ μ) : Enumerates P ν κ := by
  obtain ⟨e⟩ : Nonempty (Continuum.Index ν ↪ Continuum.Index μ) :=
    (le_def _ _).mp (((mk_ord_toType _).le.trans le).trans_eq (mk_ord_toType _).symm)
  obtain ⟨F,covers⟩ := h
  refine ⟨fun i a => F i (e a),fun X p => ?_⟩
  obtain ⟨q,l,i,hit⟩ := covers (Function.extend e X (fun _ => ⊥)) p
  refine ⟨q,l,i,fun a r k => ?_⟩
  simpa only [e.injective.extend_apply] using hit (e a) r k

namespace Iteration.Final
open SmallName.Internal Fol

variable {m : ℕ} {P : Type} [Preorder P]

theorem Clauses.enumeration (h : Clauses m P) :
    Enumerates P (base (m+1)) (base (m+2)) := by
  choose F d all using h.total
  refine ⟨F,fun Y p => ?_⟩
  obtain ⟨j,b,g⟩ := h.onto Y
  have z := (h.unique j (F j) Y (d j) b p (by rw [all]; trivial) (by rw [g]; trivial)).1
  exact ⟨p,le_rfl,j,z⟩

variable {B : Set Mu} {z : B × Kappa → Mu → Mu} {L : Bottom (m+1)}
    {e : ∀ j, Numbered (L j)} {D : Plan (Family z e)} {X : Blocks.Entries D}

theorem Result.plateau (h : Result D X) (c : Clauses m D.Cond) (j : ℕ) (le : j < m+2) :
    boolean_realize_sentence (_root_.V (Value D.Cond)) (powerEq j (m+2)) = ⊤ := by
  rw [powerEq_value h.ccc,compare_upper (c.enumeration.smaller (FiniteHeight.mono
    (Nat.le_of_lt_succ le))),lower_of_reals (Tower.inf j) (real D) h.distinct,inf_top_eq]

end Iteration.Final

namespace Preparation
open SmallName.Internal Fol Iteration

theorem final_sentence (rules : Fact3) (club : StationaryName.Jech113a)
    {m : ℕ} (height : 2 ≤ m+1) (h : Split m Unit) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), CCC P ∧ Uncollapsed P ∧
      DenseSize (base (m+2)) P ∧ Tower.Full.assertions P m = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value P))
        (overH (m+1) (Unified.sigma (m+2) (by omega))) = ⊤ ∧
      (∀ j < m+2, boolean_realize_sentence (_root_.V (Value P)) (powerEq j (m+2)) = ⊤) ∧
      Obstruction P ∧ (Large.Inamdar23 → Large.Inamdar29 →
        ∀ δ, Large.Supercompact δ → base (m+1) < δ ∧ Large.Survives δ P) := by
  obtain ⟨a,U,r,F,x,hx⟩ := h
  let S := r.read le_rfl
  have f : LevelTree.FamilyAt ℵ₀ U.first := by simpa only [base0] using F.read (Tower.regular 0)
  obtain ⟨e,D,X,k,c⟩ := S.assemble height club a.read.ch a.read.high f.independent f.normal
    (A.ArrayName.injective hx.law) (A.ArrayName.decoded hx.law)
  have exactKey : Prescribe.ExactAt (requested S.key) D.Cond :=
    fun i => (BooleanTest.Eval.remove_rep ..).trans
      (BooleanTest.Eval.exact_value i _ (fun p => k.named p i))
  exact ⟨D.Cond,_,inferInstance,k.ccc,ccc_all rules k.ccc,k.dense,Tower.Full.force c,
    Values.forces_sigma club k.ccc (by omega) c,k.plateau c,
    Limits.forced_obstruction a.read.ch k.ccc (Limits.requested_proper S.key)
      exactKey,fun b d _ h => ⟨Large.finite (b _ h) _,Large.final_order b d h k⟩⟩

theorem final_plateau (rules : Fact3) (club : StationaryName.Jech113a)
    {m : ℕ} (height : 2 ≤ m+1) (h : Split m Unit) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), CCC P ∧ Uncollapsed P ∧
      DenseSize (base (m+2)) P ∧ Tower.Full.assertions P m = ⊤ ∧
      (∀ j < m+2, boolean_realize_sentence (_root_.V (Value P)) (powerEq j (m+2)) = ⊤) ∧
      Obstruction P ∧ (Large.Inamdar23 → Large.Inamdar29 →
        ∀ δ, Large.Supercompact δ → base (m+1) < δ ∧ Large.Survives δ P) := by
  obtain ⟨P,r,u,a,b,c,d,_,e,f⟩ := final_sentence rules club height h
  exact ⟨P,r,u,a,b,c,d,e,f⟩

end Preparation

end Continuum
end
