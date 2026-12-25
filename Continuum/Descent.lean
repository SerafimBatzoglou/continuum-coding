module

public import Continuum.TreeUnions
public import Continuum.SplitPreservation

/-! # The finite descent of the tables and families

A segment retains the information that is needed even after the
selection at its lowest level. Independence is used before selection.
The chain condition for the unused trees is needed immediately after
selection, and separately at the very last selection.
-/

@[expose] public section
noncomputable section
namespace Continuum.Preparation
open Cardinal Set LevelTree FiniteHeight
open FiniteHeight.Tower (Tab Row choices topBits lowerBits)

variable {m i n : ℕ} {H J : Type}

/-- Tables and trees from i up to m, with their readings. -/
structure Segment (m i : ℕ) where
  le : i ≤ m
  tab : ∀ j, i ≤ j → j ≤ m → Tab j
  trees : ∀ j, i ≤ j → j ≤ m → Row m j
  split : ∀ j l h b, (trees j l h b).Splitting
  top : ∀ b, Tower.Upper (tab m le le_rfl) b (trees m le le_rfl b)
  step : ∀ j (l : i ≤ j) (h : j < m),
    Tower.Step (tab j l h.le) (tab (j+1) (by omega) h)
  pattern : ∀ j (l : i ≤ j) (h : j < m) b,
    (trees (j+1) (by omega) h b).HasBranch ↔ b ∈ choices h.le (trees j l h.le)

namespace Segment

def fromTop (T : Row m m) (split : ∀ b, (T b).Splitting)
    (W : Tab m) (wt : ∀ b, W.Read b (topBits T b)) : Segment m m where
  le := le_rfl
  tab j l h := (le_antisymm l h) ▸ W
  trees j l h := (le_antisymm l h) ▸ T
  split j l h := by obtain rfl := le_antisymm l h; exact split
  top := Tower.upper_of_reads T wt
  step j l h := by omega
  pattern j l h := by omega

def prepend (U : Segment m (i+1)) (T : Row m i) (split : ∀ b, (T b).Splitting)
    (W : Tab i) (wd : ∀ b, W.Read b (lowerBits (U.tab (i+1) le_rfl U.le) b))
    (br : ∀ b, (U.trees (i+1) le_rfl U.le b).HasBranch ↔ b ∈ choices (Nat.le_of_succ_le U.le) T) :
    Segment m i := by
  let tab (j : ℕ) (l : i ≤ j) (h : j ≤ m) : Tab j :=
    if a : i < j then U.tab j a h else (le_antisymm l (le_of_not_gt a)) ▸ W
  let trees (j : ℕ) (l : i ≤ j) (h : j ≤ m) : Row m j :=
    if a : i < j then U.trees j a h else (le_antisymm l (le_of_not_gt a)) ▸ T
  have lt : i < m := U.le
  refine ⟨lt.le,tab,trees,?_,?_,?_,?_⟩
  · intro j l h
    rcases l.eq_or_lt with rfl | g
    · simpa [trees] using split
    · simpa [trees,g] using U.split j g h
  · simpa [tab,trees,lt] using U.top
  · intro j l h
    have k : i < j+1 := by omega
    rcases l.eq_or_lt with rfl | g
    · simpa [tab] using Tower.step_of_reads _ wd
    · simpa [tab,k,g] using U.step j g h
  · intro j l h b
    have k : i < j+1 := by omega
    rcases l.eq_or_lt with rfl | g
    · simpa [trees] using br b
    · simpa [trees,k,g] using U.pattern j g h b

def start (T : Row m m) (split : ∀ b, (T b).Splitting)
    (p : H → Table.Cond (topBits T)) (dir : Directed (· ≥ ·) p) (meet : Table.Cond.Meets p) :
    Segment m m :=
  fromTop T split (Table.Cond.unionTable p) (Table.Cond.reads p dir meet)

def extend (U : Segment m (i+1)) (T : Row m i) (split : ∀ b, (T b).Splitting)
    (p : H → Table.Cond (lowerBits (U.tab (i+1) le_rfl U.le)))
    (dir : Directed (· ≥ ·) p) (meet : Table.Cond.Meets p)
    (f : J → Product (base i) (U.trees (i+1) le_rfl U.le) (choices (Nat.le_of_succ_le U.le) T))
    (directed : Directed (· ≥ ·) f) (tall : Product.Meets f)
    (unused : ∀ b ∉ choices (Nat.le_of_succ_le U.le) T,
      ChainCondition (base (i+1)) (U.trees (i+1) le_rfl U.le b).Node) :
    Segment m i := by
  exact U.prepend T split (Table.Cond.unionTable p) (Table.Cond.reads p dir meet)
    (Product.pattern f directed tall (U.split _ le_rfl U.le) unused)

variable (S : Segment (n+1) 1)

def key := Tower.key (S.tab 1 le_rfl S.le)

def family : Tower.Family (n+1) := S.trees

theorem supply : Tower.Supply S.key n (S.tab (n+1) S.le le_rfl) := by
  have build (k : ℕ) (h : k ≤ n) : Tower.Supply S.key k (S.tab (k+1) (by omega) (by omega)) := by
    induction k with
    | zero => exact Tower.key_encodes _
    | succ k ih =>
      rw [Tower.Supply]
      exact ⟨_,ih (by omega),S.step (k+1) (by omega) (by omega)⟩
  exact build n le_rfl

theorem correct : Tower.Correct (S.tab (n+1) S.le le_rfl) S.family :=
  ⟨S.top,fun i l h j k u v e =>
    (S.pattern i l h _).trans (Tower.choose_iff _ _ j k u v e)⟩

end Segment

namespace Segment

/-- The lower bound one level above the current one is strict here.
In particular we make no claim that older chain conditions survive. -/
theorem above {P : Type} [Preorder P] (S : Segment m (i+1)) (h : Keeps m i P)
    (j : ℕ) (l : i+1 ≤ j) (r : j < m) (b : FiniteHeight.Index m) (p : P) :
    Nonempty (BranchDecisions (S.trees (j+1) (by omega) r b) p) ↔
      b ∈ choices r.le (S.trees j l r.le) := by
  rw [← S.pattern j l r b]
  exact ⟨fun ⟨D⟩ => h.older (by omega) D,fun f => ⟨BranchDecisions.of_ground p f⟩⟩

/-- On the very last descent, keep the extra chain condition at 2. -/
def Extra (S : Segment m 1) (h : 2 ≤ m) :=
  ∀ b ∉ choices S.le (S.trees 1 le_rfl S.le),
    ChainCondition (base 2) (S.trees 2 (by omega) h b).Node

theorem last (U : Segment m 2) (T : Row m 1) (split : ∀ b, (T b).Splitting)
    (p : H → Table.Cond (lowerBits (U.tab 2 le_rfl U.le)))
    (dir : Directed (· ≥ ·) p) (meet : Table.Cond.Meets p)
    (f : J → Product (base 1) (U.trees 2 le_rfl U.le) (choices (Nat.le_of_succ_le U.le) T))
    (directed : Directed (· ≥ ·) f) (tall : Product.Meets f)
    (unused : ∀ b ∉ choices (Nat.le_of_succ_le U.le) T,
      ChainCondition (base 2) (U.trees 2 le_rfl U.le b).Node) :
    (U.extend T split p dir meet f directed tall unused).Extra U.le := by
  exact unused

theorem after_split (S : Segment m 1) (h : 2 ≤ m) (e : S.Extra h)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (j : ℕ) (l : 1 ≤ j) (r : j < m)
    (b : FiniteHeight.Index m) {B : Set Mu} (p : A.SplitOrder B) :
    Nonempty (BranchDecisions (S.trees (j+1) (by omega) r b) p) ↔
      b ∈ choices r.le (S.trees j l r.le) := by
  constructor
  · rintro ⟨D⟩
    by_contra no
    apply upper_after_first ch (by omega) (S.split _ _ _ b) (mt (S.pattern j l r b).mp no) _ D
    intro eq
    obtain rfl : j = 1 := by omega
    exact e b no
  · exact fun a => ⟨BranchDecisions.of_ground p ((S.pattern j l r b).mpr a)⟩

end Segment


end Continuum.Preparation
end
