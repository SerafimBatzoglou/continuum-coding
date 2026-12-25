import Continuum.ClosedTransfer
import Flypitch4.Zfc

/-! # A sentence bounding the size of the power set of the natural numbers -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

namespace Internal
variable {a b : Ordinal.{0}}
open Fol
variable {n : ℕ}

/-- All members of x have nonempty disjoint sets of labels in k.
Equivalently, x injects into k when k is an ordinal. -/
def injects (x k : Fin n) : bounded_formula L_ZFC n :=
  bd_ex <| bd_and (bd_all <| bd_imp (mem' (bd_var 0) (bd_var x.succ.succ)) <|
      bd_ex <| bd_and (mem' (bd_var 0) (bd_var k.succ.succ.succ))
        (mem' (pair' (bd_var 1) (bd_var 0)) (bd_var 2))) <|
    bd_all <| bd_all <| bd_all <| bd_imp
      (mem' (bd_var 0) (bd_var k.succ.succ.succ.succ)) <|
    bd_imp (bd_and (mem' (bd_var 2) (bd_var x.succ.succ.succ.succ)) <|
      bd_and (mem' (bd_var 1) (bd_var x.succ.succ.succ.succ)) <|
      bd_and (mem' (pair' (bd_var 2) (bd_var 0)) (bd_var 3))
             (mem' (pair' (bd_var 1) (bd_var 0)) (bd_var 3)))
      (bd_equal (bd_var 2) (bd_var 1))

theorem injects_eq (v : Translate.Env P n) (x k : Fin n) :
    evalF v (injects x k) = ⨆ f : Obj P,
      total (get v x) f (get v k) ⊓ functional (get v x) f (get v k) := by
  simp only [evalF,injects,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula,boolean_realize_bounded_term,V_forall,V_exists,V_eq]
  rfl

def atMost (m : ℕ) : sentence L_ZFC :=
  bd_ex (bd_and (level m 0)
    (bd_ex (bd_and (bd_equal (bd_var 0) (Powerset ω')) (injects 0 1))))

theorem atMost_eq (ccc : CCC P) (m : ℕ) :
    boolean_realize_sentence (_root_.V (Value P)) (atMost m) =
    ⨆ f : Obj P,
      total (bv_powerset bSet.omega) f (ground P (aleph m).ord) ⊓
      functional (bv_powerset bSet.omega) f (ground P (aleph m).ord) := by
  unfold atMost
  change evalF (P := P) DVec.nil _ = _
  rw [select _ (ground P (aleph m).ord) _ _
    (fun y => level_eq ccc (DVec.cons y DVec.nil) 0 m)]
  rw [select _ (bv_powerset bSet.omega) _ _ (fun _ => rfl),injects_eq]
  rfl

theorem atMost_bound {X : Type} (ccc : CCC P) {m : ℕ} (h : forcedAt p (atMost m))
    (x : X → Obj P) (mem : ∀ i, (x i ∈ᴮ bv_powerset bSet.omega).atCond p)
    (sep : ∀ i j q, q ≤ p → (x i =ᴮ x j).atCond q → i = j) : #X ≤ aleph m := by
  unfold forcedAt forced_in at h
  rw [atMost_eq ccc,le_cone,some_at] at h
  obtain ⟨r,rp,f,cf⟩ := h p le_rfl
  exact covered_bound (aleph0_le_aleph _) (ccc.collects (aleph0_le_aleph _)) ((cover_iff ..).mp cf) x
    (fun i => Value.down _ rp (mem i)) (fun i j q qr => sep i j q (qr.trans rp))

end Internal

end Continuum.SmallName
end
