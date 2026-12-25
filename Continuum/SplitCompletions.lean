import Continuum.CombinedColumns

/-! # Completing the partial rows and fixing their countable coordinates -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName Limits
open BooleanTest.Game (pick_at left_at right_at)

variable {P R V I : Type} [Preorder P] {p q : P} {S : Set R} {f : Mu → R → Value P}

open BooleanTest Test
variable {B : Set Mu} {z w : V → Mu → Mu}

theorem completePrefix (size : #V ≤ ℵ_ 2) (u : V × Mu → Mu) {S : Set Mu} (few : S.Countable) :
    ∃ z : V → Mu → Mu, Function.Injective z ∧ ∀ v i, i ∈ S → z v i = u (v,i) := by
  classical
  have card : #Mu = ℵ₁ := mk_ord_toType _
  let _ : Infinite Mu := aleph0_le_mk_iff.mp (aleph0_lt_aleph_one.le.trans_eq card.symm)
  have bound : #S < #Mu := (mk_le_aleph0_iff.mpr
    few.to_subtype).trans_lt (aleph0_lt_aleph_one.trans_eq card.symm)
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_compl_of_infinite S bound).symm
  have big : #V ≤ #(Mu → Mu) := by
    rw [mk_arrow,lift_id,card]
    refine size.trans (Size.succ_one.ge.trans ((Order.succ_le_iff.mpr (Cardinal.cantor _)).trans
      (power_le_power_right ?_)))
    simpa using ((show ((2 : ℕ) : Cardinal.{0}) < ℵ₀ from natCast_lt_aleph0).trans aleph0_lt_aleph_one).le
  obtain ⟨f⟩ := (le_def _ _).mp big
  let z (v : V) (i : Mu) := if h : i ∈ Sᶜ then f v (e.symm ⟨i,h⟩) else u (v,i)
  refine ⟨z,?_,?_⟩
  · intro v u h
    apply f.injective
    funext i
    have eq := congrFun h (e i).val
    simpa only [z,dite_eq_left (e i).property,Subtype.coe_eta,Equiv.symm_apply_apply] using eq
  · intro v i h
    exact dite_eq_right (show i ∉ Sᶜ from fun k => k h)

theorem completeRows (size : #V ≤ ℵ_ 2) (a : A (V × Mu)) :
    ∃ z : V → Mu → Mu, Function.Injective z ∧ a.Matches (Function.uncurry z) := by
  obtain ⟨z,inj,h⟩ := completePrefix size a.val (a.small.image Prod.snd)
  exact ⟨z,inj,fun _ m => h _ _ (mem_image_of_mem _ m)⟩

def Agrees (D : Set V) (ν : Mu) (z w : V → Mu → Mu) :=
  ∀ v ∈ D, ∀ i ≤ ν, z v i = w v i

theorem fixRows {a : A (V × Mu)} (m : a.Matches (Function.uncurry z)) {D : Set V}
    (sm : D.Countable) (ν : Mu) :
    ∃ b ≤ a, b.Matches (Function.uncurry z) ∧
      ∀ w, b.Matches (Function.uncurry w) → Agrees D ν z w := by
  have few : (Iic ν).Countable := by
    rw [← Iio_union_right]
    exact (countable_coe_iff.mp (mu_initial ν)).union (countable_singleton _)
  let b := A.make _ (a.small.union (sm.prod few)) (Function.uncurry z)
  have fit : b.Matches (Function.uncurry z) := A.matches_make
  refine ⟨b,A.make_le subset_union_left m,fit,?_⟩
  intro w good v hv i hi
  have d : (v,i) ∈ b.dom := Or.inr ⟨hv,hi⟩
  exact (fit _ d).trans (good _ d).symm


theorem label_local (t : V → Mu) (inj : Function.Injective z)
    {a b c : V} (d : Distinct a b c) :
    ∃ ν, ∀ w, Function.Injective w → Agrees {a,b,c} ν z w →
      Labels.label t w {a,b,c} = Labels.label t z {a,b,c} := by
  by_cases ab : t b = t a
  case neg =>
    exact ⟨Labels.zero,fun w _ _ => (Labels.mixed_label t w (by simp) (by simp) ab).trans
      (Labels.mixed_label t z (by simp) (by simp) ab).symm⟩
  by_cases ac : t c = t a
  case neg =>
    exact ⟨Labels.zero,fun w _ _ => (Labels.mixed_label t w (by simp) (by simp) ac).trans
      (Labels.mixed_label t z (by simp) (by simp) ac).symm⟩
  have same {ν} {w} (h : Agrees {a,b,c} ν z w) (i) (l : i ≤ ν) :
      z a i = w a i ∧ z b i = w b i ∧ z c i = w c i :=
    ⟨h a (by simp) i l,h b (by simp) i l,h c (by simp) i l⟩
  by_cases free : Free (Tags.G (t a)) z a b c
  · have val := Labels.free_label t z rfl free
    obtain ⟨ν,early,g⟩ := free
    refine ⟨ν,fun w _ h => (Labels.free_label t w rfl ⟨ν,?_,?_⟩).trans val.symm⟩
    · intro i l
      obtain ⟨x,y,u⟩ := same h i l.le
      rw [← x,← y,← u]
      exact early _ l
    · obtain ⟨x,y,u⟩ := same h ν le_rfl
      rwa [← x,← y,← u]
  obtain ⟨ν,early,split,val⟩ := Labels.nonfree_label t z inj rfl ab ac d free
  refine ⟨ν,fun w iw h => ?_⟩
  have together : Together w ν a b c := by
    intro i l
    obtain ⟨x,y,u⟩ := same h i l.le
    rw [← x,← y,← u]
    exact early _ l
  obtain ⟨x,y,u⟩ := same h ν le_rfl
  have apart : ¬ (w a ν = w b ν ∧ w a ν = w c ν) := by rwa [← x,← y,← u]
  have no : ¬ Free (Tags.G (t a)) w a b c := by
    rintro ⟨δ,e,g⟩
    rcases lt_trichotomy ν δ with lt | rfl | gt
    · exact apart (e _ lt)
    · rw [← x,← y,← u] at g
      exact free ⟨_,early,g⟩
    · exact (Tags.properG _ _ _ _ g).1 (together _ gt).1
  obtain ⟨δ,e,f,v⟩ := Labels.nonfree_label t w iw rfl ab ac d no
  rcases lt_trichotomy ν δ with lt | rfl | gt
  · exact (apart (e _ lt)).elim
  · exact v.trans val.symm
  · exact (f (together _ gt)).elim


end Continuum.Iteration.Prescribe
end
