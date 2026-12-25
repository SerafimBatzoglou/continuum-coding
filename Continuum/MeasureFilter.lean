import Continuum.MeasureDomain

/-! # A set name for the measure on all subsets in the extension -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Large
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {δ ζ : Cardinal.{0}}
  {x y A B : Obj P}

variable (U : NormalFine δ ζ (Value P))
variable (large : ℵ₀ < δ)

namespace NormalFine

def mass (A : Obj P) := U.U fun d => old P d ∈ᴮ A
def measure : Obj P := comprehend U.mass (bv_powerset (fullDomain δ ζ P))

include large

section
omit [Nonempty P]
theorem meet (a b : Domain δ ζ → Value P) :
    U.U (fun x => a x ⊓ b x) = U.U a ⊓ U.U b := by
  have h := U.complete Bool (mk_le_aleph0.trans_lt large)
    (fun i x => if i then a x else b x)
  simpa only [iInf_bool_eq,ite_true,ite_false,Bool.false_eq_true,inf_comm] using h

theorem mono {a b : Domain δ ζ → Value P} (e : ∀ x, a x ≤ b x) : U.U a ≤ U.U b := by
  rw [← inf_eq_left,← U.meet large]
  exact congrArg U.U (funext fun i => inf_eq_left.mpr (e i))

theorem local_mono {a b : Domain δ ζ → Value P}
    (e : ∀ d, ∀ q ≤ p, (a d).atCond q → (b d).atCond q) (h : (U.U a).atCond p) :
    (U.U b).atCond p := by
  have sub (d : Domain δ ζ) : cone p ⊓ a d ≤ b d := by
    intro q z
    apply Value.regular
    intro r l
    obtain ⟨s,k,t⟩ := z.1 r l
    exact ⟨s,k,e d s t (Value.down _ (k.trans l) z.2)⟩
  have u := U.mono large (a := fun d => cone p ⊓ a d) (b := b) sub
  rw [U.meet large (fun _ => cone p) a,U.constant] at u
  exact u p ⟨le_cone.mp le_rfl,h⟩

end

theorem mass_ext : B_ext U.mass := by
  intro x y q h
  exact U.local_mono large (a := fun d => old P d ∈ᴮ x) (b := fun d => old P d ∈ᴮ y)
    (fun _ _ l => mem_subst (eq_refl _ _) (Value.down _ l h.1)) h.2

theorem measure_iff :
    (A ∈ᴮ U.measure).atCond p ↔ (A ⊆ᴮ fullDomain δ ζ P).atCond p ∧ (U.mass A).atCond p := by
  rw [measure,comprehend_at (U.mass_ext large),← le_cone,mem_powerset_iff,le_cone]

end NormalFine

end Continuum.Large
end
