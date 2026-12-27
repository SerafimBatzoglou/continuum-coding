import OmegaAD.OrdinaryMatch

/-! A compiler for arbitrary finite universal blocks and bounded
matrices R(κ,b,h,...). The output uses κ,A as free variables. There
are three finite auxiliary blocks and the given block of R. -/
noncomputable section
namespace OmegaAD.Projection
open Continuum Value Language Logic Forcing SmallName
variable {k : ℕ}

inductive Arg (k : ℕ)
  | height | b | h | var (j : Fin k)

abbrev Rel (k : ℕ) := Language.Matrix (Arg k)
abbrev Vars (k : ℕ) := Port ⊕ (Aux ⊕ (Aux ⊕ Fin k))

def inclB : Port → Vars k
  | .height => .inl .height
  | .set => .inl .set
  | .u i => .inr (.inl i)

def inclH : Port → Vars k
  | .height => .inl .height
  | .set => .inl .set
  | .u i => .inr (.inr (.inl i))

def inclR : Arg k → Vars k
  | .height => .inl .height
  | .b => inclB (.u .y)
  | .h => inclH (.u .y)
  | .var i => .inr (.inr (.inr i))

def compile (R : Rel k) : Language.Matrix (Vars k) :=
  ((formula false).body.rename Sum.inl).and
    ((((compareBits 1).rename inclB).and ((compareBits 2).rename inclH)).imp
      (R.rename inclR))

variable {M : Type _}

def args (κ b h : M) (f : Fin k → M) : Arg k → M
  | .height => κ
  | .b => b
  | .h => h
  | .var i => f i

def assign (κ X : M) (u v w : Aux → M) (f : Fin k → M) : Vars k → M :=
  Sum.elim (fill κ X u) (Sum.elim v (Sum.elim w f))

variable (κ X : M) (u v w : Aux → M) (f : Fin k → M)

theorem restrictA : assign κ X u v w f ∘ Sum.inl = fill κ X u := rfl
theorem restrictB : assign κ X u v w f ∘ inclB = fill κ X v := by
  funext x
  cases x <;> rfl
theorem restrictH : assign κ X u v w f ∘ inclH = fill κ X w := by
  funext x
  cases x <;> rfl
theorem restrictR : assign κ X u v w f ∘ inclR = args κ (v .y) (w .y) f := by
  funext x
  cases x <;> rfl

namespace V
variable (R : Rel k)
def relates (b h : Literal.V) :=
  ∀ f, R.eval (· ∈ ·) (args height.toZFSet b h f)

def holds (X : Literal.V) :=
  ∀ u v w f, (compile R).eval (· ∈ ·) (assign height.toZFSet X u v w f)

def get (n : ℕ) (X : Literal.V) := Literal.write (decode n (Literal.trace X))

theorem eval (X : Literal.V) :
    holds R X ↔ (formula false).holds height.toZFSet X ∧ relates R (get 1 X) (get 2 X) := by
  simp only [holds,compile,Matrix.eval_and,Matrix.eval_imp,Matrix.eval_rename,restrictA,
    restrictB,restrictH,restrictR]
  constructor
  · intro h
    refine ⟨fun u => (h u u u (fun _ => X)).1,fun f => ?_⟩
    exact (h (fun _ => X) (choose 1 X) (choose 2 X) f).2 ⟨chosen _ _,chosen _ _⟩
  · intro h u v w f
    refine ⟨h.1 u,fun m => ?_⟩
    rw [exact_set (n := 1) (X := X) (u := v) m.1,exact_set (n := 2) (X := X) (u := w) m.2]
    exact h.2 f

end V
end OmegaAD.Projection
