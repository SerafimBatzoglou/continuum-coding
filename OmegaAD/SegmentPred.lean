import OmegaAD.Segment

noncomputable section
namespace OmegaAD.CS.Segment
open Continuum OmegaAD.Tree OmegaAD.Pattern
variable {d a b c : I} {x y z : ℕ} (S : Segment d)

theorem label (h : nat 0 < a) (x : ℕ) : Label a x := fun e => (h.ne e.symm).elim

open Classical in
def pred (a b : I) (y : ℕ) :=
  if h : b ≤ d ∧ a < b ∧ Label b y then (S.project h.1 h.2.1 h.2.2).choose else y

@[simp] theorem same (a : I) (x : ℕ) : S.pred a a x = x := by simp [pred]

theorem below (t : b ≤ d) (l : a < b) (m : Label b y) :
    S.edge a (S.pred a b y) b y := by
  rw [pred,dite_eq_left ⟨t,l,m⟩]
  exact (S.project t l m).choose_spec

theorem of_edge (t : b ≤ d) (v : S.edge a x b y) : S.pred a b y = x :=
  S.unique t (S.below t (S.typed t v).1 (S.typed t v).2.2) v

theorem comp (t : c ≤ d) (l : a ≤ b) (k : b ≤ c) (m : Label c z) :
    S.pred a b (S.pred b c z) = S.pred a c z := by
  rcases l.eq_or_lt with rfl|l
  · exact S.same _ _
  rcases k.eq_or_lt with rfl|k
  · rw [same]
  have v := S.below t k m
  exact (S.of_edge t (S.trans t (S.below (k.le.trans t) l (S.typed t v).2.1) v)).symm

theorem onto (t : b ≤ d) (k : a ≤ b) (m : Label a x) : ∃ y, S.pred a b y = x := by
  rcases k.eq_or_lt with rfl|k
  · exact ⟨x,S.same a x⟩
  obtain ⟨y,w⟩ := S.extend t k m
  exact ⟨y,S.of_edge t w⟩

theorem diff (t : c ≤ d) (l : c ∈ limits) (u : x ≠ y) :
    ∃ a, nat 0 < a ∧ a < c ∧ S.pred a c x ≠ S.pred a c y := by
  obtain ⟨a,i,w,h⟩ := S.separate t l u
  have k := (S.typed t w).1
  have v := S.below t k (label l.1 y)
  have e : S.pred a c x ≠ S.pred a c y := by
    intro g
    rw [S.of_edge t w] at g
    exact h (g.symm ▸ v)
  refine ⟨a,(zero_le _).lt_of_ne ?_,k,e⟩
  intro z
  exact e (((S.typed t (S.below t k (label l.1 x))).2.1 z.symm).trans
    ((S.typed t v).2.1 z.symm).symm)

def route (U : Ground) (a b : I) (x : ℕ) :=
  if d < a then U.anc a b x else if d < b then S.pred a d (U.anc d b x) else S.pred a b x

theorem route_comp (U : Ground) (ha : nat 0 < a) (l : a ≤ b) (k : b ≤ c) (z : ℕ) :
    S.route U a b (S.route U b c z) = S.route U a c z := by
  have m := label (ha.trans_le (l.trans k)) z
  by_cases j : d < a
  · simp only [route,ite_eq_left j,ite_eq_left (j.trans_le l)]
    exact U.anc_comp l k m
  by_cases w : d < b
  · simp only [route,ite_eq_right j,ite_eq_left w,ite_eq_left (w.trans_le k)]
    rw [U.anc_comp w.le k m]
  by_cases t : d < c
  · simp only [route,ite_eq_right j,ite_eq_right w,ite_eq_left t]
    exact S.comp le_rfl l (le_of_not_gt w) (U.legal t.le m)
  simp only [route,ite_eq_right j,ite_eq_right w,ite_eq_right t]
  exact S.comp (le_of_not_gt t) l k m

end OmegaAD.CS.Segment
