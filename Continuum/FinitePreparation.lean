module

public import Continuum.BottomRow

/-! # A finite schedule of model-local forcing constructions

Every edge starts with a two-valued assertion and constructs a nonempty
set order with the next assertion in Boolean names. The intermediate
assertions are fixed here, including all the row and splitting data.
This records the inputs to the iteration theorem. No identification
of a ground universe with its extension is made.
-/

@[expose] public section
noncomputable section
namespace Continuum.Preparation

open Cardinal FiniteHeight
variable {m i : ℕ}

inductive Stage where
  | adjust (i : ℕ)
  | trees | table
  | write (i : ℕ)
  | plant (i : ℕ)
  | choose (i : ℕ)
  | split | finish

def Stage.law (m : ℕ) (s : Stage) (P : Type) [Preorder P] : Prop :=
  match s with
  | .adjust i => ∀ j < i, Enumerates P (base j) (base (j+1))
  | .trees => TopTrees m P
  | .table => TopTable m P
  | .write i => LowerTable (m+1) i P
  | .plant i => LowerTrees (m+1) i P
  | .choose i => Selected (m+1) i P
  | .split => ShortClosed ℵ₁ P ∧ Split m P
  | .finish => CCC P ∧ OutputAt m P

def completed (m i : ℕ) : Stage := if i = m then .table else .choose i

theorem completed_read (le : i ≤ m) (h : (completed m i).law m Unit) :
    Nonempty (Prepared (m+1) i) := by
  unfold completed at h
  split_ifs at h with eq
  · subst i; exact TopTable.read h
  · exact Selected.read h

theorem adjust_read (h : (Stage.adjust i).law m Unit) : Lower i :=
  fun j l => (successor_truth j).mp (h j l)

theorem adjust_iff : (Stage.adjust i).law m Unit ↔ Lower i :=
  ⟨adjust_read,fun h j l => (successor_truth j).mpr (h j l)⟩

/-- The marker is the number of preliminary adjustments. After these
all remaining orders preserve every uncountable cardinal. -/
inductive Schedule (m : ℕ) : ℕ → ℕ → Stage → Stage → Prop
  | done (s) : Schedule m 0 0 s s
  | adjust {i a b t} :
      ((Stage.adjust i).law m Unit →
        ∃ (P : Type) (_ : Preorder P), Nonempty P ∧ ShortClosed (base (i+1)) P ∧
          (∀ κ ≤ base (i+1), Preserved P κ) ∧
          (Large.Inamdar23 → Large.Inamdar29 → ∀ δ, Large.Supercompact δ → Large.Survives δ P) ∧
          (Stage.adjust (i+1)).law m P) →
      Schedule m a b (.adjust (i+1)) t → Schedule m (a+1) b (.adjust i) t
  | force {s t u b} :
      (s.law m Unit → ∃ (P : Type) (_ : Preorder P), Preserving P ∧ t.law m P) →
      Schedule m 0 b t u → Schedule m 0 (b+1) s u

variable (rules : Fact3)

include rules in
theorem adjustments {a b : ℕ} {t : Stage}
    (path : Schedule m 0 b (.adjust (i+a)) t) :
    Schedule m a b (.adjust i) t := by
  induction a generalizing i with
  | zero => exact path
  | succ a ih =>
    refine .adjust (fun h => ?_) (ih (i := i+1) (by rw [show i+1+a = i+(a+1) by omega]; exact path))
    have low := adjust_read h
    obtain ⟨cards,powers,large⟩ := adjust_current rules i low
    have cl := (adjustment i low).1
    exact ⟨_,_,nonempty_of_closed (Tower.inf _) cl,cl,cards,large,powers⟩

include rules in
theorem descent {b : ℕ} {t : Stage} (le : i ≤ m)
    (path : Schedule m 0 b (completed m 0) t) :
    Schedule m 0 (b+3*i) (completed m i) t := by
  induction i with
  | zero => simpa using path
  | succ j ih =>
    have l : j < m := le
    have tail := ih l.le
    rw [completed,ite_eq_right l.ne] at tail
    rw [show b+3*(j+1) = b+3*j+1+1+1 by omega]
    refine .force (t := .write j) (fun a => ?_)
      (.force (t := .plant j) (fun a => ?_) (.force (fun a => ?_) tail))
    · obtain ⟨S⟩ := completed_read le a
      obtain ⟨P,r,h,w⟩ := lower_table rules S
      exact ⟨P,r,h.preserves,w⟩
    · obtain ⟨P,r,h,w⟩ := lower_trees (m := m+1) (i := j) rules a
      exact ⟨P,r,h.preserves,w⟩
    · obtain ⟨P,r,h,w⟩ := branch_product (m := m+1) (i := j) rules a
      exact ⟨P,r,h.preserves,w⟩

variable (club : StationaryName.Jech113a)

include rules club in
theorem after_adjustment (height : 3 ≤ m+2) :
    Schedule m 0 (3*m+4) (.adjust (m+2)) .finish := by
  have endgame : Schedule m 0 2 (completed m 0) .finish := by
    refine .force (t := .split) (fun h => ?_)
      (.force (t := .finish) (fun a => output rules club (by omega) a.2) (.done _))
    obtain ⟨S⟩ := completed_read (Nat.zero_le m) h
    obtain ⟨safe,z⟩ := split rules (by omega) S
    exact ⟨_,_,safe.preserves,(A.forcing _ S.arith.ch).2.1,z⟩
  have tail := descent rules (le_refl m) endgame
  rw [completed,ite_eq_left rfl] at tail
  rw [show 3*m+4 = 2+3*m+1+1 by omega]
  refine .force (t := .trees) (fun h => ?_) (.force (fun h => ?_) tail)
  · obtain ⟨P,r,s,z⟩ := top_trees (m := m) rules (adjust_read h)
    exact ⟨P,r,s.preserves,z⟩
  · obtain ⟨P,r,s,z⟩ := top_table (m := m) rules h
    exact ⟨P,r,s.preserves,z⟩

include rules club in
theorem arbitrary_ground (height : 3 ≤ m+2) :
    (Stage.adjust 0).law m Unit ∧ Schedule m (m+2) (3*m+4) (.adjust 0) .finish := by
  refine ⟨fun j l => by omega,adjustments rules ?_⟩
  rw [Nat.zero_add]
  exact after_adjustment rules club height

include rules club in
theorem from_L (g : GCH) (height : 3 ≤ m+2) :
    (Stage.adjust (m+2)).law m Unit ∧ Schedule m 0 (3*m+4) (.adjust (m+2)) .finish :=
  ⟨adjust_iff.mpr (g.lower _),after_adjustment rules club height⟩

end Continuum.Preparation
end
