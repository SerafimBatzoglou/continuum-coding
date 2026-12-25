module

public import Continuum.LocalTransfer

/-! # The distinct Cohen reals as explicit names -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

variable [PartialOrder P] [OrderTop P] (inf : ℵ₀ ≤ κ)

def numeral (inf : ℵ₀ ≤ κ) (P : Type) [LE P] [OrderTop P] : ℕ → SmallName κ P
  | n => .node (Fin n) (mk_lt_aleph0.le.trans inf) (fun _ => ⊤)
    (fun i => numeral inf P i.val)
termination_by n => n
decreasing_by exact i.isLt

theorem numeral_eq (n k : ℕ) (p : P) (h : same (numeral inf P n) (numeral inf P k) p) :
    n = k := by
  induction n using Nat.strong_induction_on generalizing p k with
  | ind n ih =>
    conv at h => arg 1; rw [numeral]
    conv at h => arg 2; rw [numeral]
    rw [same] at h
    rcases lt_trichotomy n k with lt|eq|gt
    · obtain ⟨r,_,i,_,g⟩ := h.2 ⟨n,lt⟩ p le_rfl le_top p le_rfl
      exact (i.isLt.ne (ih i.val i.isLt n r g)).elim
    · exact eq
    · obtain ⟨r,_,j,_,g⟩ := h.1 ⟨k,gt⟩ p le_rfl le_top p le_rfl
      exact (j.isLt.ne (ih k gt j.val r g).symm).elim

def naturals (inf : ℵ₀ ≤ κ) (P : Type) [LE P] [OrderTop P] : SmallName κ P :=
  .node ℕ (mk_nat.le.trans inf) (fun _ => ⊤) (numeral inf P)

def IsReal (inf : ℵ₀ ≤ κ) (x : SmallName κ P) (p : P) :=
  ball p x (fun y => member y (naturals inf P))

variable {I : Type}
open Cohen

noncomputable def one (i : I) (n : ℕ) : AddReals I := by
  classical
  exact ⟨fun t => if t = (i,n) then some true else none,
    (Set.finite_singleton (i,n)).subset fun t ht => by
      by_contra ne
      exact ht (by simp [show t ≠ (i,n) from ne])⟩

theorem one_val (i : I) (n : ℕ) : (one i n).val (i,n) = some true := by simp [one]

theorem one_le (i : I) (n : ℕ) (p : AddReals I) :
    p ≤ one i n ↔ p.val (i,n) = some true := by
  constructor
  · intro h
    exact (h (i,n) (by simp [Cohen.supp,one_val])).trans (one_val _ _)
  · intro h t ht
    by_cases e : t = (i,n)
    · subst t
      exact h.trans (one_val i n).symm
    · exact (ht (by simp [one,e])).elim

noncomputable def realName (inf : ℵ₀ ≤ κ) (i : I) : SmallName κ (AddReals I) :=
  .node ℕ (mk_nat.le.trans inf) (one i) (numeral inf _)

theorem realName_real (i : I) (p : AddReals I) : IsReal inf (realName inf i) p := by
  intro n q _ _
  rw [naturals,member]
  exact fun r _ => ⟨r,le_rfl,n,le_top,same.refl _ _⟩

theorem different {i j : I} (ne : i ≠ j) (p : AddReals I) :
    ¬ same (realName inf i) (realName inf j) p := by
  intro h
  obtain ⟨q,qp,n,yes,no⟩ := separate p i j ne
  rw [realName,realName,same] at h
  obtain ⟨r,rq,k,rk,eq⟩ := h.1 n q qp ((one_le ..).mpr yes) q le_rfl
  obtain rfl := numeral_eq inf n k r eq
  have val := rq (j,n) (by simp [Cohen.supp,no])
  exact Ne.symm Bool.false_ne_true (Option.some.inj
    (((one_le ..).mp rk).symm.trans (val.trans no)))

end Continuum.SmallName
