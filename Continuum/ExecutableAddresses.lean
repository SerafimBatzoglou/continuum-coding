import Continuum.ExecutableStack

/-! # The finite tree requests and the six possible next addresses -/

namespace Continuum.FiniteHeight.Tower.Executable
open Language Syntax

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {α : Type} {m i n : ℕ} {Γ : Type 1} {C : Context m Γ}

abbrev Four (α : Type) := Two (Two α)
abbrev Key (α : Type) := Existential (Option α)

def leaf (d : α) (p : Bool → α) (w : Key α) : Existential α :=
  specializeSyntax% (cert 0 0 (m := 0) rfl (C := blank 0 α) (fun _ _ => ref d)
    (table (i := 0) le_rfl p) (fun z => z.elim) (tm w)).formula

theorem leaf_eq (e : i+0 = m) (c : Cards C) {P : Γ → Tab m} (p : Tables.Named le_rfl C P)
    (j : Γ → Index m) (w : C.Term (fun γ => idx (j γ))) :
    leaf (c m le_rfl).slot (fields p) w.graph.formula = (cert 0 i e c p j w).formula := by
  rw [cert]
  rfl


def num (k : Fin 3) : Key α :=
  match k.val with
  | 0 => specializeSyntax% (Context.Term.numeral (blank 0 α) 0).graph.formula
  | 1 => specializeSyntax% (Context.Term.numeral (blank 0 α) 1).graph.formula
  | _ => specializeSyntax% (Context.Term.numeral (blank 0 α) 2).graph.formula

theorem num_eq (C : Context m Γ) (k : Fin 3) :
    num k = (Context.Term.numeral C k.val).graph.formula := by
  rcases k with ⟨_|_|_|k,hk⟩
  · rfl
  · rfl
  · rfl
  · omega

open Tuple

noncomputable def source (c : α) (w : Key α) (r d : Key (Four α)) : Key (Four α) := by
  let C := blank 0 (Four α)
  let t := Built.one (C := C) le_rfl (inf 1) (fun z => z.elim) (tm d)
  let a := (t.cons (fun z => z.elim) (ref (m := 0) (α := Four α) none).term).cons
    (fun z => z.elim) (ref (m := 0) (α := Four α) (some none)).term
  let b := (a.cons (fun z => z.elim) (tm r)).cons (fun z => z.elim)
    (tm (((w.rename (Option.map (some ∘ some))).rename (Option.map some)).rename (Option.map some)))
  exact (globalCode (C := C) (ref (some (some (some (some c))))) _ b.rank).graph.formula

def makeKey (c : α) (w : Key α) (r d : Key (Four α)) : Key (Four α) :=
  specializeSyntax% source c w r d

def address (c : α) (w : Key α) (k : Fin 3) (s : Bool) : Key (Four α) :=
  makeKey c w (num k) (num (if s then 1 else 0))

theorem key_eq (h : i ≤ m) (c : Cards C) (j : Γ → Index m)
    (w : C.Term (fun γ => idx (j γ))) (k : Fin 3) (s : Bool) :
    let l := coord h
    let R := Trees.Rep (mono h)
    let A := C.extend R
    let x := (A.last l).up l
    let y := (A.bind l).last l
    let c' := Cards.up (Cards.up (Cards.extend c R) l) l
    let w' := ((w.extend R).up l).up l
    address (c m le_rfl).slot w.graph.formula k s =
      (betweenCode h (c' m le_rfl) (fun z => j z.1.1.1) w' k (fun z => z.1.2)
        Prod.snd x.term y.term s).graph.formula := by
  let l := coord h
  let R := Trees.Rep (mono h)
  let D := ((C.extend R).bind l).bind l
  dsimp only
  unfold address
  erw [num_eq D k,num_eq D (if s then 1 else 0)]
  cases s <;> rfl

end Continuum.FiniteHeight.Tower.Executable
