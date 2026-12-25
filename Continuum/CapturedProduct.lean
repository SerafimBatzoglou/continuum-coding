import Continuum.ProjectionPacking

/-! # Preservation and product projections for the additional label forcing -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName
variable {P R V I J : Type} [Preorder P] [Preorder R] {p q : P}
    {π : Projection R P}

open Limits SmallName.Coordinates BooleanTest.Game

theorem captured_knaster [Nonempty P] (cl : Captures P) {L : Set V → RealCode}
    (A : Coordinates P (Q L)) : knasterValue A = ⊤ := by
  rw [knasterValue,binary_eq]
  apply top_unique
  intro p _ q _ g
  obtain ⟨r,_,f,h,b⟩ := (some_at ..).mp g q le_rfl
  obtain ⟨s,d,t,a⟩ := captured_linked cl h
  rw [existsRel_eq] at b
  exact b s d (pick_at t a)

def leftFactor (P R : Type) [Preorder P] [Preorder R] : Projection (P × R) P where
  proj := Prod.fst
  mono _ _ h := h.1
  lift r s l := ⟨(s,r.2),⟨l,le_rfl⟩,le_rfl⟩

theorem left_quotient (cc : PreservesCC ℵ₁ P R) :
    (leftFactor P R).QuotientCC ℵ₁ := by
  have pack : Packs (leftFactor P R) Prod.snd := by
    rintro x y ⟨r,rx,ry⟩ a ax ay
    exact ⟨(a,r),⟨ax,rx⟩,⟨ay,ry⟩,le_rfl⟩
  exact pack.of_preserved cc

theorem next_quotient (cl : ShortClosed ℵ₁ P)
    (rel : π.QuotientCC ℵ₁) (L : Set V → RealCode) :
    (forgetRight π (Q L)).QuotientCC ℵ₁ :=
  compose_cc rel (left_quotient (captured_cc (captures_quotient cl rel) L))

end Continuum.Iteration.Prescribe
end
