import Continuum.JointReals

/-! # Recovering the key and stationarity with the larger chain condition -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation LevelTree
open StationaryName Blocks Final

variable {B : Set Mu} {X I J : Type} [LinearOrder I] {L : J → LevelTree ℵ₁}
    {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J}
    {D : Plan (groundTrees (WithCohen B X) e pick)}
variable {m n : ℕ}

open FiniteHeight (base Points)
open FiniteHeight.Tower.Syntax (mu)
variable {P : Type} [Preorder P] {ρ : Cardinal.{0}}

theorem value_for_key (test : ExactAt B P) {a : Set (Points 1)} (ha : B = Preparation.requested a)
    (l : Points 1) (b : Bool) :
    Eval.test P (mu (FiniteHeight.Tower.tag (l,b))) =
      lit (Value.const P (l ∈ a)) b := by
  rw [← Eval.remove_rep,test]
  have iff : mu (FiniteHeight.Tower.tag (l,b)) ∈ B ↔ FiniteHeight.Tower.digit a l = b := by
    rw [ha,Preparation.requested_iff]
    constructor
    · rintro ⟨k,h⟩
      obtain ⟨rfl,e⟩ := Prod.mk.inj (FiniteHeight.Tower.tag.injective h)
      exact e
    · exact fun e => ⟨l,by rw [e]⟩
  apply Value.ext
  intro p
  cases b
  · rw [← Bool.not_eq_true,FiniteHeight.Tower.digit_iff] at iff
    exact ⟨fun m _ _ => iff.mp m,fun n => iff.mpr (n p le_rfl)⟩
  · exact iff.trans (FiniteHeight.Tower.digit_iff ..)

theorem key_for (test : ExactAt B P) {a : Set (Points 1)} (ha : B = Preparation.requested a)
    (y : Points 1 → Value P) (p : P) :
    (selectKey y).atCond p ↔ ∀ l, Same p (y l) (Value.const P (l ∈ a)) := by
  simp only [selectKey,all_at,value_for_key test ha,reads_iff]

theorem miss_tag {Y : Name ρ P} {q : P} (no : ¬ (StationaryName.tag Y).atCond q) :
    ∃ r ≤ q, ∃ C : Set (Index ρ), IsClub C ∧ ∀ i ∈ C, ((Y i)ᶜ).atCond r := by
  rw [StationaryName.tag,all_at] at no
  obtain ⟨C,h⟩ := not_forall.mp no
  rw [some_at] at h
  unfold SmallName.dense at h
  push Not at h
  obtain ⟨r,l,u⟩ := h
  exact ⟨r,l,C.val,C.property,fun i m t k => u t k ⟨i,m⟩⟩

theorem same_tag {p : P} {Y Z : Name ρ P} (h : ∀ i, Same p (Y i) (Z i)) :
    Same p (StationaryName.tag Y) (StationaryName.tag Z) := by
  intro q l
  rw [StationaryName.tag, StationaryName.tag, all_at, all_at]
  refine forall_congr' fun D => ?_
  rw [some_at,some_at]
  constructor
  · intro m r k
    obtain ⟨s,u,i,e⟩ := m r k
    exact ⟨s,u,i,(h i.val s (u.trans (k.trans l))).mp e⟩
  · intro m r k
    obtain ⟨s,u,i,e⟩ := m r k
    exact ⟨s,u,i,(h i.val s (u.trans (k.trans l))).mpr e⟩

end Continuum.Iteration.Prescribe
end
