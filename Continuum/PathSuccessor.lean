import Continuum.ShortPaths

/-! # Splitting every node while retaining the same bound on level size -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

theorem index_list {I : Type} [Nonempty I] (sz : #I ≤ θ) :
    ∃ f : Index θ → I, Function.Surjective f := by
  obtain ⟨e⟩ := (le_def _ _).mp (sz.trans_eq (mk_ord_toType θ).symm)
  exact ⟨Function.invFun e,(Function.leftInverse_invFun e.injective).surjective⟩

theorem child_agree (m : Agree p i x y) (gap : ∀ k < j, k ≤ i)
    (b : Bool) (v : (lit (x i) b).atCond p) : Agree p j x (child y i b) := by
  intro k t q l
  rcases (gap k t).eq_or_lt with rfl|lt
  · rw [child,ite_eq_left rfl]
    cases b
    · exact ⟨fun g => False.elim (v q l g),fun g => False.elim (Bool.false_ne_true g)⟩
    exact ⟨fun _ => rfl,fun _ => Value.down _ l v⟩
  rw [child,ite_eq_right lt.ne]
  exact m k lt q l

theorem success (inf : ℵ₀ ≤ θ) (g : Good p i T)
    (lt : i < j) (gap : ∀ k < j, k ≤ i) :
    ∃ U, Good p j U ∧ Equal p i T U := by
  have := Index.nonempty inf
  obtain ⟨f,surj⟩ := index_list (Iteration.ListName.prod inf (mk_ord_toType θ).le
    (mk_le_aleph0.trans inf : #Bool ≤ θ))
  let U : Level P θ ρ := fun a => child (T (f a).1) i (f a).2
  have e : Equal p i T U := by
    apply Equal.of_entries
    · exact fun a => (Through.entry p i T (f a).1).change (child_before _ _ _ _)
    · intro a
      obtain ⟨b,d⟩ := surj (a,true)
      refine (Through.entry p i U b).change ?_
      rw [show U b = child (T a) i true by simp [U,d]]
      exact (child_before _ _ _ _).symm
  refine ⟨U,?_,e⟩
  intro k d t
  rcases d.eq_or_lt with rfl|l
  · intro q l x m r h
    obtain ⟨s,v,a,w⟩ := (e q l x).mpr (m i lt) r h
    obtain ⟨z,y,b,c⟩ : ∃ z ≤ s, ∃ b, (lit (x i) b).atCond z := by
      obtain ⟨z,y,c|c⟩ := (x i).casesAt s
      · exact ⟨z,y,true,c⟩
      exact ⟨z,y,false,c⟩
    obtain ⟨u,d⟩ := surj (a,b)
    exact ⟨z,y.trans v,u,by simpa only [U,d] using child_agree (w.down y) gap b c⟩
  exact (g.change e) k (gap k l) t

end Continuum.Preparation.Batch.Grove
end
