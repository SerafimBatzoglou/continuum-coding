import OmegaAD.OrderImage

/-! Countable ordinal codes on a cone. At zero the dummy constant map
has the empty strict order. For positive starts even a surjection suffices. -/
noncomputable section
namespace OmegaAD.Pattern
open Continuum

@[simp] theorem nat_rank (n : ℕ) : Index.rank (nat n) = n := by simp [nat,Packing.nat]

theorem zero_le (x : I) : nat 0 ≤ x := by
  rw [← not_lt,← Index.rank_lt_rank,nat_rank]
  simp

theorem zero_start : Start (nat 0) := by
  rintro ⟨b,h⟩
  exact (inc_higher b).not_ge (h.le.trans (zero_le b))

def length (a : I) := if a = nat 0 then inc a else a

theorem length_inj {a b : I} (s : Start a) (t : Start b) (h : length a = length b) :
    a = b := by
  unfold length at h
  split at h <;> split at h
  · exact inc.injective h
  · exact (t ⟨_,h⟩).elim
  · exact (s ⟨_,h.symm⟩).elim
  · exact h

structure Presentation {P : Type} [Preorder P] (p : P) (a : I) where
  maps : P → ℕ → I → Prop
  down : ∀ {q r n i}, r ≤ q → maps q n i → maps r n i
  valid : ∀ {q n i}, q ≤ p → maps q n i → i < length a
  total : ∀ {q}, q ≤ p → ∀ n, ∃ r ≤ q, ∃ i, maps r n i
  onto : ∀ {q}, q ≤ p → ∀ i < length a, ∃ r ≤ q, ∃ n, maps r n i

namespace Presentation
variable {P : Type} [Preorder P] {p q : P} {a b : I}
    (A : Presentation p a) (B : Presentation p b)
def SameOrder (q : P) : Prop :=
  ∀ r ≤ q, ∀ n m x y u v, A.maps r n x → A.maps r m y →
    B.maps r n u → B.maps r m v → (x < y ↔ u < v)

theorem same_values (l : q ≤ p) (e : A.SameOrder B q) (x : I) :
    ∀ r ≤ q, ∀ n y, A.maps r n x → B.maps r n y → x = y := by
  induction x using (wellFounded_lt (α := I)).induction with
  | h x ih =>
    intro r k n y hx hy
    rcases lt_trichotomy x y with h | h | h
    · obtain ⟨s,m,w,hw⟩ := B.onto (k.trans l) x (h.trans (B.valid (k.trans l) hy))
      obtain ⟨t,d,z,hz⟩ := A.total (m.trans (k.trans l)) w
      have g := d.trans m
      have f := d.trans (m.trans k)
      have zx := (e t f w n z x x y hz (A.down g hx) (B.down d hw) (B.down g hy)).mpr h
      exact (zx.ne (ih z zx t f w x hz (B.down d hw))).elim
    · exact h
    · obtain ⟨s,m,w,hw⟩ := A.onto (k.trans l) y (h.trans (A.valid (k.trans l) hx))
      obtain ⟨t,d,z,hz⟩ := B.total (m.trans (k.trans l)) w
      have g := d.trans m
      have f := d.trans (m.trans k)
      have zy := (e t f w n y x z y (A.down d hw) (A.down g hx) hz (B.down g hy)).mp h
      exact (zy.ne (ih y h t f w z (A.down d hw) hz).symm).elim

theorem unique (s : Start a) (t : Start b) (l : q ≤ p) (e : A.SameOrder B q) : a = b := by
  apply length_inj s t
  rcases lt_trichotomy (length a) (length b) with h | h | h
  · obtain ⟨r,k,n,hn⟩ := B.onto l _ h
    obtain ⟨v,m,x,hx⟩ := A.total (k.trans l) n
    exact ((A.valid (m.trans (k.trans l)) hx).ne
      (A.same_values B l e x v (m.trans k) n _ hx (B.down m hn))).elim
  · exact h
  · obtain ⟨r,k,n,hn⟩ := A.onto l _ h
    obtain ⟨v,m,x,hx⟩ := B.total (k.trans l) n
    exact ((B.valid (m.trans (k.trans l)) hx).ne
      (A.same_values B l e _ v (m.trans k) n _ (A.down m hn) hx).symm).elim
end Presentation

abbrev Slot := ℕ → ℕ → ℕ

def probe (T : Column) (a : I) (n : ℕ) : Prop :=
  Q T (jump a 1) (jump a 3) (jump a 4) (jump a (5+n))

def Coded {P : Type} [Preorder P] (p : P) (T : P → Column) (pair : Slot) : Prop :=
  ∀ a, Start a → ∃ A : Presentation p a,
    ∀ q ≤ p, ∀ n m x y, A.maps q n x → A.maps q m y →
      (probe (T q) a (pair n m) ↔ x < y)

end OmegaAD.Pattern
