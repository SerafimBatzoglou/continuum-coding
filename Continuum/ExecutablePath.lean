import Continuum.ExecutableFork

/-! # The executable tree recursion for arbitrary finite heights -/

namespace Continuum.FiniteHeight.Tower.Executable
open Language Syntax

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {α : Type} {m i n : ℕ} {Γ : Type 1} {C : Context m Γ}

def path {m : ℕ} : (n i : ℕ) → i+n = m → {α : Type} →
    Slots m α → (Bool → α) → Key α → Existential α
  | 0, _, _, _, c, p, w => leaf (c m le_rfl) p w
  | n+1, i, e, _, c, p, w =>
    fork (c i (by omega)) fun k s =>
      path n (i+1) (by omega)
        (fun j h => some (some (some (some (c j h)))))
        (fun b => some (some (some (some (p b)))))
        (address (c m le_rfl) w k s)

theorem path_eq (e : i+n = m) (c : Cards C) {P : Γ → Tab m} (p : Tables.Named le_rfl C P)
    (j : Γ → Index m) (w : C.Term (fun γ => idx (j γ))) :
    path n i e (slots c) (fields p) w.graph.formula = (cert n i e c p j w).formula := by
  induction n generalizing i Γ with
  | zero => rw [path]; exact leaf_eq e c p j w
  | succ n ih =>
    have h : i ≤ m := by omega
    have e' : i+1+n = m := by omega
    let l := coord h
    let R := Trees.Rep (mono h)
    let A := C.extend R
    let x := (A.last l).up l
    let y := (A.bind l).last l
    let c' := Cards.up (Cards.up (Cards.extend c R) l) l
    let p' := ((p.extend R).up l).up l
    let w' := ((w.extend R).up l).up l
    let j' (k : Fin 3) (s : Bool) := fun z : ((Γ × Context.Witness R) × Points i) × Points i =>
      between h (j z.1.1.1,k,z.1.2,z.2,s)
    let w'' (k : Fin 3) (s : Bool) := betweenCode h (c' m le_rfl) (fun z => j z.1.1.1)
      w' k (fun z => z.1.2) Prod.snd x.term y.term s
    have eq (k : Fin 3) (s : Bool) :
        path n (i+1) e' (slots c') (fields p') (address (c m le_rfl).slot w.graph.formula k s) =
        (cert n (i+1) e' c' p' (j' k s) (w'' k s)).formula := by
      erw [key_eq h c j w k s]
      exact ih e' c' p' (j' k s) (w'' k s)
    rw [path,cert]
    let u := fun k s => (cert n (i+1) e' c' p' (j' k s) (w'' k s)).formula
    have aux : fork (c i h).slot u = sampleFork (c i h).slot u := rfl
    refine Eq.trans (congrArg (fork (c i h).slot) (funext fun k => funext (eq k))) ?_
    refine Eq.trans aux ?_
    rfl

end Continuum.FiniteHeight.Tower.Executable
