import SingularShape
noncomputable section
namespace Singular.Rows
open Continuum Language Godel Syntax Cardinal Ordinal Ranks SingularProduct Read
open LevelTree
variable {W : Type 1} {α : Type} {v : Env W α} {a b c d e f : W → Z}
def Complete (M t r L P i : Z) :=
  ∀ R ∈ M, (¬FitsIn M t R) → (∀ x ∈ R, x ∈ r ∧ IsNode r L i x) →
    (∀ x ∈ R, ∀ y ∈ R, ∃ z ∈ R, Extends P i z x ∧ Extends P i z y) →
    SomeNode r L i fun z _ => ∀ x ∈ R, Extends P i z x

theorem synComplete (j : Term v a) (u : Term v b) (k : Term v c) (s : Term v d)
    (t : Term v e) (h : Term v f) :
    Built v (fun w => Complete (a w) (b w) (c w) (d w) (e w) (f w)) := by
  unfold Complete
  repeat' nodeStep

variable {n : ℕ} {L P i M R : Z} {T : LevelTree (ht n)}

theorem widthBound (n : ℕ) : width n ≤ ht n := FiniteHeight.mono (Nat.le_succ _)

theorem narrow (l : Local K M) (m : R ∈ M) :
    (¬FitsIn M (widthSet n) R) ↔ R.card < width n := by
  rw [widthSet,l.fits (localCard l _) m,htEq,not_le]

theorem valuesOf {J : Type} (f : J → Z) :
    ∀ x ∈ ZFSet.range f, ∃ j, f j = x :=
  fun _ h => ZFSet.mem_range.mp h

theorem atIdx (x : Z) (m : x ∈ R) : ∃ i, (Height.enum R i).val = x := by
  obtain ⟨i,e⟩ := (Height.enum R).surjective ⟨x,m⟩
  exact ⟨_,congrArg Subtype.val e⟩

theorem Models.complete (h : Models L P i T) (l : Local K M) :
    Complete M (widthSet n) (heightSet n) L P i ↔ NodeClosed (width n) T := by
  constructor
  · intro s J f sz dir
    let g (j : J) := nodeId (f j)
    let A := ZFSet.range g
    have sm := ZFSet.lift_card_range_le (f := g)
    simp only [Cardinal.lift_id] at sm
    have m : A ∈ M :=
      incl l (gather g (sz.le.trans (widthBound _)) fun j => ptSmall _)
    have nodes (x : Z) (k : x ∈ A) : x ∈ heightSet n ∧ IsNode (heightSet n) L i x := by
      obtain ⟨j,rfl⟩ := valuesOf g x k
      exact (h.node _).mpr ⟨f j,rfl⟩
    have common (x : Z) (k : x ∈ A) (y : Z) (d : y ∈ A) :
        ∃ z ∈ A, Extends P i z x ∧ Extends P i z y := by
      obtain ⟨u,rfl⟩ := valuesOf g x k
      obtain ⟨v,rfl⟩ := valuesOf g y d
      obtain ⟨w,a,b⟩ := dir u v
      exact ⟨_,ZFSet.mem_range_self w,(h.le _ _).mpr a,(h.le _ _).mpr b⟩
    obtain ⟨z,t⟩ := (h.some _).mp (s A m ((narrow l m).mpr (sm.trans_lt sz)) nodes common)
    exact ⟨z,fun j => (h.le _ _).mp (t _ (ZFSet.mem_range_self j))⟩
  · intro cl A m small nodes dir
    have a (j : Height.Idx A) := (h.node _).mp (nodes _ (Height.enum A j).property)
    choose f eq using a
    have directed : Directed (· ≥ ·) f := by
      intro u v
      obtain ⟨x,b,c,d⟩ := dir _ (Height.enum A u).property _ (Height.enum A v).property
      obtain ⟨w,rfl⟩ := atIdx x b
      rw [← eq w,← eq u] at c
      rw [← eq w,← eq v] at d
      exact ⟨w,(h.le _ _).mp c,(h.le _ _).mp d⟩
    obtain ⟨z,b⟩ := cl f ((narrow l m).mp small) directed
    apply (h.some _).mpr
    refine ⟨z,?_⟩
    intro x k
    obtain ⟨j,rfl⟩ := atIdx x k
    rw [← eq j]
    exact (h.le _ _).mpr (b j)

end Singular.Rows
end
