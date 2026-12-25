import Continuum.InitialOrdinal
import Flypitch4.Zfc

/-! # Transfer for closed sentences over H of an internally defined successor cardinal -/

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

variable {U E : Type} [Fintype U] [Fintype E]

/-- Over H of the successor of aleph m. The surrounding sentence has no parameters. -/
def overH (m : ℕ) (φ : PiTwo U E) : sentence L_ZFC :=
  bd_ex (bd_and (level m 0) (claim φ 0))

theorem overH_eq (ccc : CCC P) (m : ℕ) (φ : PiTwo U E) :
    boolean_realize_sentence (_root_.V (Value P)) (overH m φ) =
      truth φ.relative (fun _ => domain (aleph m) P) := by
  unfold overH
  change evalF (P := P) DVec.nil _ = _
  rw [select _ (ground P (aleph m).ord) _ _
    (fun y => level_eq ccc (DVec.cons y DVec.nil) 0 m)]
  exact claim_eq (aleph0_le_aleph _) (ccc.collects (aleph0_le_aleph _)) _ _ rfl φ

def forcedAt (p : P) (f : sentence L_ZFC) :=
  forced_in (cone p) (_root_.V (Value P)) f

theorem overH_iff (ccc : CCC P) (p : P) (m : ℕ) (φ : PiTwo U E) :
    forcedAt p (overH m φ) ↔ forces (aleph m) p φ := by
  unfold forcedAt forced_in
  rw [overH_eq ccc,le_cone,domain_iff]

theorem cohen {I J : Type} {m : ℕ} (large : aleph m ≤ #I) (e : I ↪ J)
    {p : Cohen.AddReals I} {φ : PiTwo U E} (h : forcedAt p (overH m φ)) :
    forcedAt (Cohen.push (e.prodMap (Function.Embedding.refl ℕ)) p) (overH m φ) :=
  (overH_iff (cohen_ccc J) _ m φ).mpr
    (add_reals (aleph0_le_aleph _) large e ((overH_iff (cohen_ccc I) p m φ).mp h))

theorem modus {A B : sentence L_ZFC}
    (pr : ZFC ⊢ₛ' (bd_imp A B : sentence L_ZFC)) (ha : forcedAt p A) :
    forcedAt p B := by
  have h := boolean_soundness (β := Value P) pr (S := _root_.V (Value P)) inferInstance
  rw [inf_axioms_top_of_models (models P)] at h
  change (⊤ : Value P) ≤ boolean_realize_sentence (_root_.V (Value P)) A ⟹
    boolean_realize_sentence (_root_.V (Value P)) B at h
  exact le_cone.mpr ((imp_at ..).mp (h p trivial) p le_rfl (le_cone.mp ha))

end Internal

end Continuum.SmallName
end
