import OmegaAD.Conditions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace OmegaAD.Spec
open Set OmegaAD.Tree
variable {ε x y : ℚ}

def squash (ε x : ℚ) := ε * x / (1 + x)

theorem squash_pos (e : 0 < ε) (u : 0 < x) : 0 < squash ε x :=
  div_pos (mul_pos e u) (by linarith)

theorem squash_lt (e : 0 < ε) (u : 0 < x) : squash ε x < ε := by
  rw [squash,div_lt_iff₀ (by linarith : 0 < 1 + x)]
  linarith

theorem squash_le (e : ε ≤ 1) (u : 0 < x) : squash ε x ≤ x := by
  rw [squash,div_le_iff₀ (by linarith : 0 < 1 + x)]
  exact (mul_le_mul_of_nonneg_right e u.le).trans (by nlinarith)

theorem squash_strict (e : 0 < ε) (u : 0 < x) (l : x < y) :
    squash ε x < squash ε y := by
  rw [squash,squash,div_lt_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)]
  linarith only [mul_lt_mul_of_pos_left l e]

theorem margin {X : Type} (s : Set X) (fin : s.Finite) (f : X → ℚ)
    (pos : ∀ x ∈ s, 0 < f x) :
    ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ s, ε ≤ f x := by
  classical
  induction s,fin using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨e,k,l,b⟩ := ih (fun _ m => pos _ (mem_insert_of_mem _ m))
    refine ⟨min e (f x),lt_min k (pos _ (mem_insert ..)),(min_le_left ..).trans l,?_⟩
    rintro _ (rfl|m)
    · exact min_le_right ..
    · exact (min_le_left ..).trans (b _ m)

namespace Cond
variable {T : Ground} {p q : Cond T} {a b : I} {i j : ℕ}

theorem gap (e : q ≤ p) (m : p.ht < a) (l : a ≤ q.ht) (x : ℕ) :
    0 < q.pay a x - p.value a x := by
  have k : Label a x := fun t => ((Pattern.zero_le _).not_gt (m.trans_eq t)).elim
  rw [value,← e.same _ le_rfl]
  exact sub_pos.mpr (q.strict l (T.pred_below m k))

theorem earlier (p : Cond T) (d : T.below a i b j) (l : a ≤ p.ht) (m : p.ht < b) :
    p.pay a i ≤ p.value b j := by
  rw [value,← T.anc_of d]
  rcases l.eq_or_lt with rfl|k
  · exact le_rfl
  exact (p.strict le_rfl (T.anc_lt k m.le (T.typed d).2.2)).le

def shrink (p q : Cond T) (ε : ℚ) (a : I) (x : ℕ) :=
  if p.ht < a ∧ a ≤ q.ht then p.value a x + squash ε (q.pay a x - p.value a x)
    else q.pay a x

theorem shrink_le (e : q ≤ p) (u : ε ≤ 1) (a : I) (x : ℕ) :
    shrink p q ε a x ≤ q.pay a x := by
  unfold shrink
  split
  · rename_i h
    linarith only [squash_le u (gap e h.1 h.2 x)]
  exact le_rfl

theorem shrink_strict (e : q ≤ p) (u : 0 < ε) (k : b ≤ q.ht) (d : T.below a i b j) :
    shrink p q ε a i < shrink p q ε b j := by
  obtain ⟨l,_,leg⟩ := T.typed d
  by_cases m : p.ht < b
  · rw [shrink,shrink,ite_eq_left (show p.ht < b ∧ b ≤ q.ht from ⟨m,k⟩)]
    by_cases n : p.ht < a
    · have eq : p.value a i = p.value b j := by
        rw [← p.at_anc n.le l.le leg,T.anc_of d]
      rw [ite_eq_left ⟨n,l.le.trans k⟩,eq]
      exact add_lt_add_right (squash_strict u (eq ▸ gap e n (l.le.trans k) i)
        (sub_lt_sub_right (q.strict k d) _)) _
    · rw [ite_eq_right (fun h => n h.1),e.same a (le_of_not_gt n)]
      exact (p.earlier d (le_of_not_gt n) m).trans_lt
        (lt_add_of_pos_right _ (squash_pos u (gap e m k j)))
  · have n : ¬ p.ht < a := fun h : p.ht < a => m (h.trans l)
    simpa [shrink,n,m] using q.strict k d

def compress (e : q ≤ p) (u : 0 < ε) (w : ε ≤ 1) : Cond T where
  ht := q.ht
  pay := shrink p q ε
  off a h x := by simp [shrink,not_le.mpr h,q.off a h x]
  strict h d := shrink_strict e u h d
  book := q.book
  count := q.count
  early := q.early
  honors Γ h H m := (q.honors Γ h H m).lower (fun _ _ _ => shrink_le e w _ _)

theorem compress_le (e : q ≤ p) (u : 0 < ε) (w : ε ≤ 1) : compress e u w ≤ p := by
  refine ⟨e.ht,?_,e.sub⟩
  intro a h
  funext x
  change shrink p q ε a x = p.pay a x
  simp [shrink,not_lt.mpr h,e.same a h]

theorem capped (e : q ≤ p) (u : 0 < ε) (w : ε ≤ 1) (l : p.ht < q.ht) (x : ℕ) :
    (compress e u w).pay q.ht x < p.value q.ht x + ε := by
  change shrink p q ε q.ht x < _
  rw [shrink,ite_eq_left ⟨l,le_rfl⟩]
  exact add_lt_add_right (squash_lt u (gap e l le_rfl x)) _

end Cond
end OmegaAD.Spec
