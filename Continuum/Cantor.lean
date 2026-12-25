module

public import Mathlib.Data.Nat.Pairing

/-! # The triangular pairing of §3, including its inverse -/

@[expose] public section
namespace Continuum.Cantor

def base : ℕ → ℕ
  | 0 => 0
  | n+1 => base n + (n+1)

def pair (a l : ℕ) : ℕ := base (a+l) + l

theorem right_le_pair (a l : ℕ) : l ≤ pair a l := Nat.le_add_left _ _

theorem twice (n : ℕ) : 2 * base n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [base, Nat.mul_add, ih]
    rw [Nat.mul_comm n (n+1), Nat.mul_comm 2 (n+1), ← Nat.mul_add]

theorem equation (a l : ℕ) : 2 * pair a l = (a+l) * (a+l+1) + 2*l := by
  rw [pair, Nat.mul_add, twice]

theorem step (n : ℕ) : base (n+1) = base n + (n+1) := rfl

theorem gap {a b c d : ℕ} (h : a+b < c+d) : pair a b < pair c d := by
  have mono : StrictMono base := strictMono_nat_of_lt_succ (fun n => by rw [step n]; omega)
  have t := mono.monotone (show a+b+1 ≤ c+d from h)
  rw [step (a+b)] at t
  unfold pair
  omega

theorem inj {a b c d : ℕ} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have e : a+b = c+d := le_antisymm (le_of_not_gt (fun l => (gap l).ne h.symm))
    (le_of_not_gt (fun l => (gap l).ne h))
  rw [pair, pair, e] at h
  omega

def unpair : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    match unpair n with
    | (0,b) => (b+1,0)
    | (a+1,b) => (a,b+1)

@[simp] theorem pair_unpair (n : ℕ) : pair (unpair n).1 (unpair n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unpair]
    generalize unpair n = v at *
    obtain ⟨_ | a,b⟩ := v
    · simp [pair,base] at *
      omega
    · simp only [pair] at *
      rw [show a+1+b = a+(b+1) by omega] at ih
      omega

@[simp] theorem unpair_pair (a b : ℕ) : unpair (pair a b) = (a,b) := by
  have h := inj (pair_unpair (pair a b))
  exact Prod.ext h.1 h.2

end Continuum.Cantor
