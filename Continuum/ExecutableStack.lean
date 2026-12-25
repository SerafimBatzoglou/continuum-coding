import Continuum.ExecutableInputs

/-! # An executable table stack and its agreement with the typed compiler -/

namespace Continuum.FiniteHeight.Tower.Executable
open Language Syntax

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {α : Type} {m i n : ℕ} {Γ : Type 1} {C : Context m Γ}

abbrev Two (α : Type) := Option (Option α)
abbrev Slots (m : ℕ) (α : Type) := ∀ i, i ≤ m → α

def bindTable (c : α) (f : Existential (Two α)) : Existential α :=
  specializeSyntax% (Tables.someTable (height := 1) (ρ := base 1) le_rfl (ref c)
    (fun _ _ => True) ⟨f,fun z => z.1.elim⟩).formula

def tableStep (c d : α) (q : Bool → Two α) : Existential (Two α) :=
  specializeSyntax% (step (i := 1) (m := 2) (C := blank 2 (Two α)) le_rfl
    (fun j _ => ref (some (some (if j = 1 then c else d))))
    (table (i := 1) (mono (by decide)) (fun b => if b then none else some none))
    (table (i := 2) (mono le_rfl) q)).formula

def stack {m : ℕ} : (n : ℕ) → n+1 ≤ m → {α : Type} →
    Slots m α → α → (Bool → α) → Existential α
  | 0, h, _, c, a, p => initial (c 1 h) a p
  | j+1, h, _, c, a, q =>
    let t := Nat.le_of_succ_le h
    bindTable (c (j+1) t)
      ((stack j t (fun i g => some (some (c i g))) (some (some a))
        (fun b => if b then none else some none)).and
        (tableStep (c (j+1) t) (c (j+2) h) (fun b => some (some (q b)))))

def slots (c : Cards C) : Slots m C.Slot := fun i h => (c i h).slot

def fields {k : ℕ} {P : Γ → Tab k} {h : base k ≤ base m} (p : Tables.Named h C P) :=
  fun s => (p.ref s).slot

theorem stack_eq (h : n+1 ≤ m) (c : Cards C) {a : Γ → V m} (A : C.Ref a)
    {Q : Γ → Tab (n+1)} (q : Tables.Named (mono h) C Q) :
    stack n h (slots c) A.slot (fields q) = (supply n h c A q).formula := by
  induction n generalizing Γ with
  | zero =>
    rw [stack,supply]
    exact initial_eq h (c _ h) A q
  | succ j ih =>
    let t := Nat.le_of_succ_le h
    let R := Tables.Rep (mono t)
    let p := Tables.Named.fresh C (mono t)
    let c' := Cards.extend c R
    rw [stack,supply]
    have e := ih t c' (A.extend R) p
    have hp : fields p = (fun b => if b then none else some none) := by
      funext b
      cases b <;> rfl
    rw [hp] at e
    exact congrArg (fun f => bindTable (c _ t).slot
      (f.and (tableStep (c _ t).slot (c _ h).slot (fields (q.extend R))))) e

end Continuum.FiniteHeight.Tower.Executable
