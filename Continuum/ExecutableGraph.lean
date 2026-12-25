import Continuum.ExecutableSelector

/-! # Joining the selector, table stack and two tree tests into a bounded matrix -/

namespace Continuum.FiniteHeight.Tower.Executable
open Language Syntax

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {α : Type} {m i n : ℕ} {Γ : Type 1} {C : Context m Γ}

def body (n : ℕ) (h : 2 ≤ n+1) (c : Slots (n+1) α)
    (w : Key α) (x d : α) : Existential α :=
  let t : Slots (n+1) (Option α) := fun i g => some (c i g)
  let u : Slots (n+1) (Two (Option α)) := fun i g => some (some (t i g))
  let p : Bool → Two (Option α) := fun s => if s then none else some none
  let ok := Existential.fromBounded (Language.Matrix.subset none (t 1 (by omega)))
  let key := selector (t 1 (by omega)) (t 2 h) none
  let data := stack n le_rfl u (some (some none)) p
  let term := (w.rename (Option.map some)).rename (Option.map (some ∘ some))
  let rest := pairOfSides n u p term (some (some (some x))) (unitBit (some (some (some d))))
  Existential.ex (ok.and (key.and (bindTable (t _ le_rfl) (data.and rest))))

variable {C : Context (n+1) Γ}

theorem body_eq (h : 2 ≤ n+1) (c : Cards C) (b : Γ → Index (n+1))
    (w : C.Term (fun γ => idx (b γ))) {x : Γ → V (n+1)} (X : C.Ref x)
    (d : Γ → Bool) (D : C.Ref (fun γ => bit (n+1) (d γ))) :
    body n h (slots c) w.graph.formula X.slot D.slot = (program h c b w X d D).formula := by
  have l : 1 ≤ n+1 := by omega
  let R := Tables.Rep (le_refl (base (n+1)))
  let a := C.last id
  let t : Cards (C.bind id) := fun i v => (c i v).up id
  let p := Tables.Named.fresh (C.bind id) (le_refl (base (n+1)))
  let u := Cards.extend t R
  let ok := (a.subset (t _ l)).code
  let D' := (D.up id).extend R
  have key := selector_eq h t a
  have st := stack_eq (n := n) le_rfl u (a.extend R) p
  have tree := sides_eq u p (fun z => b z.1.1) ((w.up id).extend R)
    ((X.up id).extend R) (fun z => d z.1.1) (bitCode (C := (C.bind id).extend R) (fun z => d z.1.1) D')
  have hp : fields p = (fun s => if s then none else some none) := by
    funext s
    cases s <;> rfl
  rw [hp] at st tree
  exact congrArg Existential.ex (congrArg (Existential.and ok.formula)
    (congrArg₂ Existential.and key (congrArg (bindTable (t _ le_rfl).slot)
      (congrArg₂ Existential.and st tree))))

open Template

def graphMatrix (n : ℕ) (h : 2 ≤ n+1) : Language.Matrix (Params (n+1)) :=
  let c : Slots (n+1) (Params (n+1)) := fun i t => .inl ⟨i,Nat.lt_succ_of_le t⟩
  (body n h c (variableKey (.inr .index)) (.inr .x) (.inr .bit)).check.rename wire

theorem graphMatrix_eq (n : ℕ) (h : 2 ≤ n+1) : graphMatrix n h = matrix h := by
  have e := body_eq h (cards _) Prod.fst (indexTerm _) (x := fun z => z.2.1)
    ⟨.inr .x,fun _ => rfl⟩ (fun z => z.2.2) ⟨.inr .bit,fun _ => rfl⟩
  exact congrArg (fun f => f.check.rename wire) e

end Continuum.FiniteHeight.Tower.Executable
