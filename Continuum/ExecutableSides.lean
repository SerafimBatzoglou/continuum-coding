import Continuum.ExecutablePath

/-! # Executable checks at the subset and stationarity positions -/

namespace Continuum.FiniteHeight.Tower.Executable
open Language Syntax

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {α : Type} {m i n : ℕ} {Γ : Type 1} {C : Context m Γ}

noncomputable def sourceBase (k : α) (w z : Key α) (s : Bool) : Key α :=
  (bottomCode (C := blank 0 α) (ref k) (fun x => x.elim)
    (tm w) (fun x => x.elim) (tm z) s).graph.formula

def start (k : α) (w z : Key α) (s : Bool) : Key α :=
  if s then specializeSyntax% sourceBase k w z true
  else specializeSyntax% sourceBase k w z false

def chooseBit (b : Language.Matrix α) (f : Bool → Existential α) : Existential α :=
  ((Existential.fromBounded b).and (f true)).or ((Existential.fromBounded b.neg).and (f false))

def side (n : ℕ) (c : Slots (n+1) α) (p : Bool → α)
    (w z : Key α) (f : Language.Matrix α) : Existential α :=
  chooseBit f fun s => path n 1 (Nat.add_comm ..) c p (start (c _ le_rfl) w z s)

def variableKey (x : α) : Key α :=
  Existential.fromBounded (Language.Matrix.eq none (some x))

def pairOfSides (n : ℕ) (c : Slots (n+1) α) (p : Bool → α)
    (w : Key α) (x : α) (f : Language.Matrix α) : Existential α :=
  let k := c _ le_rfl
  let b := side n c p w (variableKey k) f
  let a := side n (fun i h => some (c i h)) (some ∘ p)
    (w.rename (Option.map some)) (variableKey none) (.mem none (some x))
  (Existential.all k a).and b

variable {C : Context (n+1) Γ}

theorem side_eq (c : Cards C) {P : Γ → Tab (n+1)} (p : Tables.Named le_rfl C P)
    (b : Γ → Index (n+1)) (w : C.Term (fun γ => idx (b γ)))
    (η : Γ → Option (Points (n+1))) (z : C.Term (fun γ => idx (position (n+1) (η γ))))
    (d : Γ → Bool) (f : C.Bounded (fun γ => d γ = true)) :
    side n (slots c) (fields p) w.graph.formula z.graph.formula f.formula =
      (oneSide c p b w η z d f).formula := by
  have e (s : Bool) : path n 1 (Nat.add_comm ..) (slots c) (fields p)
      (start (c _ le_rfl).slot w.graph.formula z.graph.formula s) =
      (cert n 1 (Nat.add_comm ..) c p (fun γ => bottom (n+1) (b γ,η γ,s))
        (bottomCode (c _ le_rfl) b w η z s)).formula := by
    refine Eq.trans ?_ (path_eq ..)
    apply congrArg
    cases s <;> rfl
  exact congrArg (chooseBit f.formula) (funext e)

theorem sides_eq (c : Cards C) {P : Γ → Tab (n+1)} (p : Tables.Named le_rfl C P)
    (b : Γ → Index (n+1)) (w : C.Term (fun γ => idx (b γ)))
    {x : Γ → V (n+1)} (X : C.Ref x)
    (d : Γ → Bool) (f : C.Bounded (fun γ => d γ = true)) :
    pairOfSides n (slots c) (fields p) w.graph.formula X.slot f.formula =
      (sides c p b w X d f).formula := by
  let k := c (n+1) le_rfl
  let z : C.Term (fun _ => idx (position (n+1) none)) :=
    k.term.congr fun _ => Subtype.ext (congrArg Ordinal.toZFSet (last_eq _).symm)
  let i := C.last point
  let a := fun u : Γ × Points (n+1) => digit (view (x u.1)) u.2
  have lo := side_eq (Cards.up c point) (p.up point) (fun u => b u.1)
    (w.up point) (fun u => some u.2) (lift le_rfl Prod.snd i.term)
    a ((i.inside (X.up point)).congr fun u => (digit_iff (view (x u.1)) u.2).symm)
  exact congrArg₂ Existential.and (congrArg (Existential.all k.slot) lo)
    (side_eq c p b w (fun _ => none) z d f)

end Continuum.FiniteHeight.Tower.Executable
