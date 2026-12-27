import SingularAdaptEscape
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

open SmallName Internal Language
open FiniteHeight.Template.Boolean
variable [Nonempty P] {q : P} {α : Type}
theorem omega (v : α → Obj P) (a : α) (h : Bounds top P)
    (m : Packed top (v a)) :
    truth (Language.Matrix.omega a) v = v a =ᴮ ground P Ordinal.omega0 := by
  rw [Language.Matrix.omega,truth,truth_ordinal,truth,truth_limit,truth]
  simp only [truth,truth_limit,Language.Matrix.add_none]
  apply Value.ext
  intro p
  constructor
  · rintro ⟨o,u,b⟩
    have small := h.ordinal m o
    apply Value.regular
    intro q l
    obtain ⟨s,d,t,_,e⟩ := (mem_ground ..).mp small q l
    rcases lt_trichotomy t Ordinal.omega0 with lt|eq|gt
    · exact False.elim (finite_not_limit lt s (limit_subst e (Value.down _ (d.trans l) u)))
    · exact ⟨s,d,eq ▸ e⟩
    · have inside := mem_subst (eq_refl _ _) (eq_flip e) (mem_lt gt s)
      exact False.elim ((imp_at ..).mp ((all_at ..).mp b _) s (d.trans l) inside s le_rfl
        (omega_limit s))
  · intro e
    refine ⟨(Internal.ordinal_iff ..).mpr (ord_eq_subst (eq_flip e) (ground_ord _ _)),
      limit_subst (eq_flip e) (omega_limit _),?_⟩
    apply (all_at ..).mpr
    intro x
    apply (imp_at ..).mpr
    intro q l h r k a
    have mem := mem_subst (eq_refl _ _) (Value.down _ l e) h
    obtain ⟨s,d,t,lt,u⟩ := (mem_ground ..).mp mem r k
    exact finite_not_limit lt s (limit_subst u (Value.down _ d a))


end Singular.Signal.Adapt
end
