import Continuum.Specialize

/-! # The fixed existential test as executable syntax -/

namespace Continuum.FiniteHeight.Tower.Executable
open Language Syntax

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {α : Type} {m i n : ℕ} {Γ : Type 1} {C : Context m Γ}

def test : Existential Assembly.Bit := specializeSyntax% TestFormula.uniform

theorem test_eq : test = TestFormula.uniform := rfl

def nodes : {α : Type} → Language.Matrix α → ℕ
  | _, .mem .. => 1
  | _, .eq .. => 1
  | _, .neg p => nodes p + 1
  | _, .and p q => nodes p + nodes q + 1
  | _, .all _ p => nodes p + 1

end Continuum.FiniteHeight.Tower.Executable
