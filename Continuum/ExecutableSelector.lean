import Continuum.ExecutableSides
import Continuum.ExecutableTest

/-! # Compiling the fixed selector with no semantic parameters -/

namespace Continuum.FiniteHeight.Tower.Executable
open Language Syntax

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {α : Type} {m i n : ℕ} {Γ : Type 1} {C : Context m Γ}

open Assembly

noncomputable def sampleTag (α : Type) (s : Bool) : Key (Option α) :=
  (tagCode (C := blank 1 (Option α)) le_rfl (fun z => z.elim)
    (ref none).term s).graph.formula

def tagTerm (α : Type) (s : Bool) : Key (Option α) :=
  if s then specializeSyntax% sampleTag α true
  else specializeSyntax% sampleTag α false

def selector (u v a : α) : Existential α :=
  let f := bitArgs (some (some u)) (some (some v)) none
  Existential.all u (chooseBit (.mem none (some a)) (fun s =>
    Existential.ex ((tagTerm α s).and (test.rename f))))

theorem selector_eq (h : 2 ≤ m) (c : Cards C) {a : Γ → V m} (A : C.Ref a) :
    selector (c 1 (by omega)).slot (c 2 h).slot A.slot = (select h c A).formula := by
  unfold selector
  rw [test_eq]
  rfl

end Continuum.FiniteHeight.Tower.Executable
