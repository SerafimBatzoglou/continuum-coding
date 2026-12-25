import Continuum.Specialize

/-! # Inputs for specialization and the initial table check -/

namespace Continuum.FiniteHeight.Tower.Executable
open Language Syntax

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {α : Type} {m i n : ℕ} {Γ : Type 1} {C : Context m Γ}

/-- To specialize a constructor, give it the desired slots and no semantic samples.
The equations below are then checked for *all* semantic samples. -/
abbrev blank (m : ℕ) (α : Type) : Context m PEmpty.{2} :=
  ⟨α,fun z => z.elim⟩

def ref (a : α) {v : PEmpty.{2} → V m} : (blank m α).Ref v := ⟨a,fun z => z.elim⟩

def table {i : ℕ} (h : base i ≤ base m) (p : Bool → α) :
    Tables.Named h (blank m α) (fun z => z.elim) :=
  ⟨fun _ z => z.elim,fun s => ref (p s),fun _ z => z.elim⟩

def tm (w : Existential (Option α)) {a : PEmpty.{2} → V m} : (blank m α).Term a :=
  ⟨⟨w,fun z => z.1.elim⟩⟩

def initial (c a : α) (p : Bool → α) : Existential α :=
  specializeSyntax% (encodes (m := 1) le_rfl (ref c)
    (a := fun z => z.elim) (ref a) (table (i := 1) (mono le_rfl) p)).formula

theorem initial_eq (h : 1 ≤ m) (c : C.Ref (fun _ => carrier h))
    {a : Γ → V m} (A : C.Ref a) {P : Γ → Tab 1} (p : Tables.Named (mono h) C P) :
    initial c.slot A.slot (fun s => (p.ref s).slot) = (encodes h c A p).formula := by
  rfl

end Continuum.FiniteHeight.Tower.Executable
