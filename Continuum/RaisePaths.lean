import Continuum.AllPaths

/-! # Raising a named approximation to any prescribed height -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

variable {D : I → Iio h → Value P} {Y : I → Iio h → Path P ρ} {u v : Iio h}

variable {H : Hits P θ (Iio h)}

theorem next_level (s : Resources P θ ρ) (g : Normal p h B) :
    ∃ T, Covers p h B T ∧ Good p h T := by
  by_cases lim : Limit h
  · exact cap g s lim
  unfold Limit at lim
  push Not at lim
  obtain ⟨j,t,gap⟩ := lim
  obtain ⟨T,m,d⟩ := success s.inf (g.good j t) t gap
  exact ⟨T,fun i l => (g.same i j (gap i l) t).trans (d.cut (gap i l)),m⟩

theorem raise (s : Resources P θ ρ) (g : Good p i T) (le : i ≤ h) :
    ∃ U, Good p h U ∧ Equal p i T U := by
  classical
  have advance (j : Index ρ) (B : Levels P θ ρ) :
      ∃ U, Normal p j B → Covers p j B U ∧ Good p j U := by
    by_cases b : Normal p j B
    · obtain ⟨U,w,v⟩ := next_level s b
      exact ⟨U,fun _ => ⟨w,v⟩⟩
    exact ⟨T,fun d => False.elim (b d)⟩
  choose next ok using advance
  let B := wellFounded_lt.fix (C := fun _ : Index ρ => Level P θ ρ)
    (fun j prev => if j ≤ i then T else next j (fun k => if d : k < j then prev k d else T))
  let before (j : Index ρ) := fun k => if k < j then B k else T
  have eq (j) : B j = if j ≤ i then T else next j (before j) := by
    conv => lhs; unfold B; rw [WellFounded.fix_eq]
    simp only [before,B,dite_eq_ite]
  have old (j) (l : j ≤ i) : B j = T := by rw [eq,ite_eq_left l]
  have at' (j k) (t : k < j) : before j k = B k := ite_eq_left t
  have all (j) : Good p j (B j) ∧ Covers p j B (B j) := by
    induction j using WellFounded.induction (wellFounded_lt (α := Index ρ)) with
    | h j ih =>
      by_cases l : j ≤ i
      · rw [old j l]
        refine ⟨g.cut l,fun k t => ?_⟩
        rw [old k (t.le.trans l)]
        exact fun _ _ _ => Iff.rfl
      have m : Normal p j (before j) :=
        ⟨fun k t => by rw [at' j k t]; exact (ih k t).1,by
          intro k r kr t
          rw [at' j k (kr.trans_lt t),at' j r t]
          rcases kr.eq_or_lt with rfl|lt
          · exact fun _ _ _ => Iff.rfl
          exact (ih r t).2 k lt⟩
      obtain ⟨u,v⟩ := ok j (before j) m
      rw [eq j,ite_eq_right l]
      exact ⟨v,fun k t => by rw [← at' j k t]; exact u k t⟩
  refine ⟨B h,(all h).1,?_⟩
  rcases le.eq_or_lt with rfl|lt
  · rw [old i le_rfl]
    exact fun _ _ _ => Iff.rfl
  rw [← old i le_rfl]
  exact (all h).2 i lt

end Continuum.Preparation.Batch.Grove
end
