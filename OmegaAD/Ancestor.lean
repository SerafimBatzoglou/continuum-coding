import OmegaAD.Tree
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Linarith

/-! Predecessor maps for the countable specialization forcing. The
map is total for convenience. All its laws require a legal endpoint. -/
noncomputable section
namespace OmegaAD.Tree.Ground
variable (T : Ground) {a b c : I} {x y z : ℕ}

open Classical in
def anc (a b : I) (y : ℕ) : ℕ :=
  if t : a < b ∧ Label b y then (T.project t.1 t.2).choose else y

@[simp] theorem anc_self (b : I) (y : ℕ) : T.anc b b y = y := by simp [anc]

theorem pred_below (l : a < b) (m : Label b y) : T.below a (T.anc a b y) b y := by
  rw [anc,dite_eq_left ⟨l,m⟩]
  exact (T.project l m).choose_spec

theorem anc_of (h : T.below a x b y) : T.anc a b y = x :=
  T.unique (T.pred_below (T.typed h).1 (T.typed h).2.2) h

theorem legal (l : a ≤ b) (m : Label b y) : Label a (T.anc a b y) := by
  rcases l.eq_or_lt with rfl|l
  · rwa [anc_self]
  exact (T.typed (T.pred_below l m)).2.1

theorem anc_comp (l : a ≤ b) (k : b ≤ c) (m : Label c z) :
    T.anc a b (T.anc b c z) = T.anc a c z := by
  rcases l.eq_or_lt with rfl|l
  · exact T.anc_self _ _
  rcases k.eq_or_lt with rfl|k
  · rw [anc_self]
  exact (T.anc_of (T.trans (T.pred_below l (T.legal k.le m)) (T.pred_below k m))).symm

theorem anc_lt (l : a < b) (k : b ≤ c) (m : Label c z) :
    T.below a (T.anc a c z) b (T.anc b c z) := by
  rw [← T.anc_comp l.le k m]
  exact T.pred_below l (T.legal k m)

theorem separate (hc : c ∈ limits) (d : x ≠ y) :
    ∃ a < c, T.anc a c x ≠ T.anc a c y := by
  obtain ⟨a,i,h,m⟩ := T.hausdorff hc d
  have l := (T.typed h).1
  refine ⟨a,l,fun e => m ?_⟩
  rw [← T.anc_of h,e]
  exact T.pred_below l (fun t => (hc.1.ne t.symm).elim)

end OmegaAD.Tree.Ground
