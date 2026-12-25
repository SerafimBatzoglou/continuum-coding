module

public import Continuum.ListSyntax

/-! # Bounded tests for the extra bit of the unified enumeration -/

@[expose] public section
namespace Continuum.FiniteHeight
open Language

variable {W : Type 1} {α : Type}

def Empty (R : W → W → Prop) (d : W) := ¬ ∃ x, R x d
def UnitBit (R : W → W → Prop) (d : W) :=
  ¬ Empty R d ∧ ∀ x, R x d → Empty R x

def Club (R : W → W → Prop) (c k : W) :=
  Checks.Subset R c k ∧
  (∀ i, R i k → ∃ j, R j k ∧ ¬ R j i ∧ R j c) ∧
  ∀ i, R i k → ((∃ j, R j i ∧ R j c) ∧
    ∀ j, R j i → ∃ l, R l i ∧ R j l ∧ R l c) → R i c

def Meets (R : W → W → Prop) (x c : W) := ∃ i, R i x ∧ R i c

def Stationary (R : W → W → Prop) (k x : W) := ∀ c, Club R c k → Meets R x c

def empty (d : α) := (Matrix.ex d (.eq none none)).neg
def unitBit (d : α) := (empty d).neg.and (Matrix.all d (empty none))

def club (c k : α) : Matrix α :=
  let unb := Matrix.all k (Matrix.ex (some k)
    ((Matrix.mem none (some none)).neg.and (Matrix.mem none (some (some c)))))
  let pos := Matrix.ex (α := Option α) none (Matrix.mem none (some (some c)))
  let approx := Matrix.all (α := Option α) none (Matrix.ex (some none)
    ((Matrix.mem (some none) none).and (Matrix.mem none (some (some (some c))))))
  (Matrix.subset c k).and (unb.and
    (Matrix.all k ((pos.and approx).imp (Matrix.mem none (some c)))))

def meets (x c : α) := Matrix.ex x (Matrix.mem none (some c))

variable (R : W → W → Prop) (v : α → W)

theorem empty_eval (d : α) : (empty d).eval R v ↔ Empty R (v d) := by
  simp [empty,Empty]

theorem unit_eval (d : α) : (unitBit d).eval R v ↔ UnitBit R (v d) := by
  simp only [unitBit,Matrix.eval_and,Matrix.eval_neg,empty_eval,Matrix.eval_all,Matrix.add_none,UnitBit]

theorem club_eval (c k : α) : (club c k).eval R v ↔ Club R (v c) (v k) := by
  simp only [club,Club,Matrix.eval_subset,Matrix.eval_mem,Matrix.eval_and,Matrix.eval_neg,
    Matrix.eval_ex,Matrix.eval_all,Matrix.add_some,Matrix.add_none,Matrix.eval_imp]

theorem meets_eval (x c : α) : (meets x c).eval R v ↔ Meets R (v x) (v c) := by
  simp [meets,Meets]

variable {m : ℕ}

theorem empty_iff (d : V m) : Empty mem d ↔ d.val = ∅ := by
  constructor
  · intro h
    exact ZFSet.ext fun x => ⟨fun hx => (h ⟨⟨x,d.property.mem hx⟩,hx⟩).elim,
      fun hx => (ZFSet.notMem_empty _ hx).elim⟩
  · rintro e ⟨x,hx⟩
    exact ZFSet.notMem_empty x.val (e ▸ (show x.val ∈ d.val from hx))

theorem unit_iff (d : V m) : UnitBit mem d ↔ d.val = {∅} := by
  constructor
  · rintro ⟨ne,h⟩
    obtain ⟨y,hy⟩ := not_not.mp ne
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_singleton]
    constructor
    · intro hx
      exact (empty_iff _).mp (h ⟨x,d.property.mem hx⟩ hx)
    · intro e
      rwa [e,← (empty_iff _).mp (h y hy)]
  · intro e
    refine ⟨fun h => ?_, fun x hx => (empty_iff _).mpr ?_⟩
    · have a : (∅ : ZFSet.{0}) ∈ d.val := by simp [e]
      exact h ⟨⟨_,d.property.mem a⟩,a⟩
    · exact ZFSet.mem_singleton.mp (e ▸ (show x.val ∈ d.val from hx))

end Continuum.FiniteHeight
