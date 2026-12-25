import Lean
import Continuum.Unified

/-! # Specializing typed formula constructors to raw, executable syntax

Unfold the proof-carrying wrappers, stopping at the syntax constructors. This is an
elaborator optimization only. In particular it is never used as a decision procedure.
The compiler must accept the resulting definitions as executable, and the kernel
checks the separate equations relating them to the original definitions.
-/

namespace Continuum.Generation
open Lean Meta Elab Term

def keep (s : Name) : Bool :=
  [`Continuum.Language.Matrix,`Continuum.Language.Existential,`Option,`Function].any
    (fun n => n.isPrefixOf s)

elab "specializeSyntax% " t:term : term <= expected => do
  let e ← instantiateMVars (← elabTermEnsuringType t expected)
  withTransparency .all do
    withCanUnfoldPred (fun _ i => pure (!keep i.name)) do
      reduce e

end Continuum.Generation
