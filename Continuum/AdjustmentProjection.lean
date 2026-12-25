import Continuum.IteratedArithmetic

/-! # A surjective presentation of the current-power iteration -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}


def peel (i : ℕ) : Forcing (i+1) ≃o Adjust (width i) × Forcing i where
  toEquiv := (Fin.snocEquiv (fun j : Fin (i+1) => Adjust (width j.val))).symm
  map_rel_iff' := by
    intro a b
    constructor
    · intro h j
      refine Fin.lastCases ?_ (fun x => ?_) j
      · exact h.1
      · exact h.2 x
    · exact fun h => ⟨h _, fun _ => h _⟩

def extendProjection (s : StageData P i) (π : Projection (Forcing i) P) :
    Projection (Forcing (i+1)) (Step s) where
  proj f := ⟨π.proj (peel i f).2,(peel i f).1⟩
  mono f g h := (Step.present s).mono
    (show (π.proj (peel i f).2,(peel i f).1) ≤ (π.proj (peel i g).2,(peel i g).1)
      from ⟨π.mono ((peel i).monotone h).2,((peel i).monotone h).1⟩)
  lift f b h := by
    obtain ⟨c,l,e⟩ := Step.lift s _ _ _ h
    obtain ⟨g,k,d⟩ := π.lift (peel i f).2 b.prev h.1
    refine ⟨(peel i).symm (c,g),?_,?_⟩
    · rw [← (peel i).le_iff_le,OrderIso.apply_symm_apply]
      exact ⟨l,k⟩
    · rw [OrderIso.apply_symm_apply]
      exact le_trans (b := (⟨b.prev,c⟩ : Step s))
        ⟨d,fun _ t a => ⟨t,a,fun _ _ _ => Iff.rfl⟩⟩ e

theorem Iterated.presentation (it : Iterated n P) :
    ∃ π : Projection (Forcing n) P, Function.Surjective π.proj := by
  induction it with
  | zero =>
    refine ⟨⟨fun _ => (),fun _ _ _ => le_rfl, fun p _ _ => ⟨p,le_rfl,le_rfl⟩⟩,?_⟩
    exact fun _ => ⟨fun j => Fin.elim0 j,rfl⟩
  | @succ i Q _ s _ ih =>
    obtain ⟨π,onto⟩ := ih
    refine ⟨extendProjection s π,?_⟩
    rintro ⟨p,a⟩
    obtain ⟨g,rfl⟩ := onto p
    exact ⟨(peel i).symm (a,g),by simp only [extendProjection,OrderIso.apply_symm_apply]⟩

end Continuum.Preparation.Batch
end
