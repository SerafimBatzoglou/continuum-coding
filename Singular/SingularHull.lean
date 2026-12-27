import Continuum.Absoluteness
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Finset.Lattice.Fold
/-! A small hull for one bounded membership matrix. Only failed bounded
    universal instances and separating elements need Skolem functions. -/
noncomputable section
namespace SingularHull
open Cardinal Continuum Continuum.Language
abbrev Z := ZFSet.{0}
variable {κ : Cardinal.{0}} {α : Type} {s t : Z}

theorem sumSmall (inf : ℵ₀ ≤ κ) (a : s.card ≤ κ) (b : t.card ≤ κ) : (s ∪ t).card ≤ κ :=
  ZFSet.card_union_le.trans ((add_le_add a b).trans_eq (Cardinal.add_eq_self inf))

def pick (R : Z → Prop) : Z := by
  classical
  exact if h : ∃ x, R x then Classical.choose h else ∅
theorem picked (R : Z → Prop) (h : ∃ x, R x) : R (pick R) := by
  unfold pick
  rw [dite_eq_left h]
  exact Classical.choose_spec h

def choices (s : Z) (R : (α → Z) → Z → Prop) : Z :=
  ZFSet.range fun v : α → Height.Idx s => pick (R (fun i => (Height.enum s (v i)).val))

theorem sizeChoices [Fintype α] (R : (α → Z) → Z → Prop) (inf : ℵ₀ ≤ κ)
    (hs : s.card ≤ κ) : (choices s R).card ≤ κ := by
  let f (v : α → Height.Idx s) := pick (R (fun i => (Height.enum s (v i)).val))
  have h := ZFSet.lift_card_range_le (f := f)
  simp only [Cardinal.lift_id,mk_arrow,mk_fintype] at h
  exact h.trans ((power_le_power_right hs).trans (power_nat_le inf))

theorem hasChoice (R : (α → Z) → Z → Prop) (v : α → Z) (hv : ∀ i, v i ∈ s)
    (h : ∃ x, R v x) : ∃ x ∈ choices s R, R v x := by
  let f (i) := (Height.enum s).symm ⟨v i,hv i⟩
  refine ⟨pick (R v),ZFSet.mem_range.mpr ⟨f,?_⟩,picked _ h⟩
  simp [f]

def miss (a : α) (p : Matrix (Option α)) (v : α → Z) (x : Z) :=
  x ∈ v a ∧ ¬p.eval belongs (Matrix.add v x)

def extra (s : Z) : {α : Type} → Matrix α → Z
  | _, .mem _ _ => ∅
  | _, .eq _ _ => ∅
  | _, .neg p => extra s p
  | _, .and p q => extra s p ∪ extra s q
  | _, .all a p => choices s (miss a p) ∪ extra s p

theorem sizeExtra (p : Matrix α) [inst : Fintype α] (inf : ℵ₀ ≤ κ)
    (hs : s.card ≤ κ) : (extra s p).card ≤ κ := by
  revert inst
  induction p with
  | mem | eq => simp [extra]
  | neg p ih => intro t; exact @ih t
  | and p q ih jh => intro t; exact sumSmall inf (@ih t) (@jh t)
  | all a p ih => intro t; exact sumSmall inf (sizeChoices (miss a p) inf hs) (@ih inferInstance)

def diff (v : Bool → Z) (x : Z) := ¬(x ∈ v true ↔ x ∈ v false)
def next (p : Matrix α) (s : Z) := s ∪ (choices s diff ∪ extra s p)
def tower (p : Matrix α) (s : Z) : ℕ → Z
  | 0 => s
  | n+1 => next p (tower p s n)

theorem extend (p : Matrix α) [Fintype α] (inf : ℵ₀ ≤ κ) (hs : s.card ≤ κ) :
    ∃ (S : ℕ → Z) (A : Z), S 0 = s ∧ A.card ≤ κ ∧
      (∀ x, x ∈ A ↔ ∃ n, x ∈ S n) ∧ (∀ n, S (n+1) = next p (S n)) := by
  have sz (n) : (tower p s n).card ≤ κ := by
    induction n with
    | zero => exact hs
    | succ n ih => exact sumSmall inf ih (sumSmall inf (sizeChoices _ inf ih) (sizeExtra p inf ih))
  obtain ⟨A,h,m⟩ := Height.union_small inf (tower p s) (mk_nat.le.trans inf) sz
  exact ⟨_,A,rfl,h,m,fun _ => rfl⟩

variable {S : ℕ → Z} {A : Z}
def Extensional (A : Z) := ∀ x ∈ A, ∀ y ∈ A, (∀ z ∈ A, z ∈ x ↔ z ∈ y) → x = y

theorem fit [Fintype α] (inc : ∀ n, S n ⊆ S (n+1))
    (m : ∀ x, x ∈ A ↔ ∃ n, x ∈ S n) (v : α → Z) (hv : ∀ i, v i ∈ A) :
    ∃ n, ∀ i, v i ∈ S n := by
  have h (i) := (m _).mp (hv i)
  choose f hf using h
  let n := Finset.univ.sup f
  refine ⟨n,fun i => ?_⟩
  have le : f i ≤ n := Finset.le_sup (Finset.mem_univ _)
  exact Nat.le_induction (motive := fun j _ => v i ∈ S j) (hf i) (fun j _ h => inc j h) n le

theorem extensional (inc : ∀ n, S n ⊆ S (n+1))
    (m : ∀ x, x ∈ A ↔ ∃ n, x ∈ S n) (sep : ∀ n, choices (S n) diff ⊆ S (n+1)) :
    Extensional A := by
  intro x hx y hy same
  let v (b : Bool) := if b then x else y
  have inside (b) : v b ∈ A := by cases b <;> simp [v,hx,hy]
  obtain ⟨n,h⟩ := fit inc m v inside
  apply ZFSet.ext
  intro z
  by_contra bad
  obtain ⟨w,hw,d⟩ := hasChoice diff v h ⟨z,bad⟩
  exact d (same w ((m _).mpr ⟨n+1,sep n hw⟩))
end SingularHull
