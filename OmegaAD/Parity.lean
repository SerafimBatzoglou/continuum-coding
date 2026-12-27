import OmegaAD.Coordinates

noncomputable section
namespace OmegaAD
open Continuum
def Start (a : I) := ¬ ∃ b, inc b = a

def jump (a : I) : ℕ → I
  | 0 => a
  | n+1 => inc (jump a n)

@[simp] theorem jump_zero (a : I) : jump a 0 = a := rfl
@[simp] theorem jump_succ (a : I) (n : ℕ) : jump a (n+1) = inc (jump a n) := rfl

theorem jump_mono (a : I) : StrictMono (jump a) :=
  strictMono_nat_of_lt_succ fun _ => inc_higher _

theorem has_start (a : I) : ∃ b n, Start b ∧ jump b n = a := by
  induction a using (wellFounded_lt (α := I)).induction with
  | h a ih =>
    by_cases h : ∃ b, inc b = a
    · obtain ⟨b,rfl⟩ := h
      obtain ⟨c,n,start,e⟩ := ih b (inc_higher _)
      exact ⟨c,n+1,start,congrArg inc e⟩
    · exact ⟨a,0,h,rfl⟩

theorem jump_inj {a b : I} (s : Start a) (t : Start b) {m n : ℕ}
    (h : jump a m = jump b n) : a = b ∧ m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨h,rfl⟩
    | succ n => exact (s ⟨_,h.symm⟩).elim
  | succ m ih =>
    cases n with
    | zero => exact (t ⟨_,h⟩).elim
    | succ n =>
      obtain ⟨e,rfl⟩ := ih (n := n) (inc.injective h)
      exact ⟨e,rfl⟩

def alt : ℕ → Bool
  | 0 => false
  | n+1 => !(alt n)

def odd (a : I) := alt (has_start a).choose_spec.choose

theorem odd_jump {a : I} (s : Start a) (n : ℕ) : odd (jump a n) = alt n := by
  unfold odd
  apply congrArg alt
  have h := (has_start (jump a n)).choose_spec.choose_spec
  exact (jump_inj h.1 s h.2).2

theorem Start.even {a : I} (s : Start a) : odd a = false := odd_jump s 0

@[simp] theorem odd_inc (a : I) : odd (inc a) = !odd a := by
  obtain ⟨b,n,s,rfl⟩ := has_start a
  rw [← jump_succ,odd_jump s,odd_jump s,alt]

theorem odd_pre {a : I} (h : odd a = true) : ∃ b < a, odd b = false := by
  by_cases s : ∃ b, inc b = a
  · obtain ⟨b,rfl⟩ := s
    exact ⟨b,inc_higher _,by simpa using h⟩
  · exact (Bool.false_ne_true ((Start.even s).symm.trans h)).elim

theorem gap {a b : I} (h : a < b) (e : odd a = odd b) : inc a < b := by
  refine lt_of_le_of_ne (inc_le.mpr h) ?_
  rintro rfl
  rw [odd_inc] at e
  cases odd a <;> simp_all

theorem parity_late (a : I) (x : Bool) : ∃ b > a, odd b = x := by
  by_cases h : odd (inc a) = x
  · exact ⟨_,inc_higher a,h⟩
  · exact ⟨_,(inc_higher a).trans (inc_higher _),by
      rw [odd_inc]
      generalize odd (inc a) = b at *
      cases b <;> cases x <;> simp_all⟩
end OmegaAD
