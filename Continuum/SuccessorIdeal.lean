import Continuum.IdealValues
import Continuum.ClosedPlateau

/-! # The successor ideal and the three power values in the final Boolean universe -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation
open Cardinal FiniteHeight SmallName SmallName.Internal Template.Boolean Fol

variable {m : ℕ} {P : Type} [Preorder P] [Nonempty P]

def DefinesIdeal (P : Type) [Preorder P] [Nonempty P] (h : 3 ≤ m+2) :=
  let F := Tower.Syntax.matrix (n := m) (by omega)
  ∀ x : Obj P,
    existsIn (Ideal.inputs (topSet P (m+1)) x) (Ideal.yes F) (hereditary (base (m+2))) =
      nonstationary (m+1) x ∧
    existsIn (Ideal.inputs (topSet P (m+1)) x) (Ideal.no F) (hereditary (base (m+2))) =
      (nonstationary (m+1) x)ᶜ

theorem defines_ideal (ccc : CCC P) (h : 3 ≤ m+2)
    (sat : boolean_realize_sentence (_root_.V (Value P))
      (overH (m+1) (Unified.sigma (m+2) h)) = ⊤) : DefinesIdeal P h := by
  have t (p : P) := sigma_ideal ccc h (p := p)
    (le_top.trans sat.ge) le_rfl
  exact fun x => ⟨Value.ext fun p => (t p x).1,Value.ext fun p => (t p x).2⟩

theorem final_ideal (rules : Fact3) (club : StationaryName.Jech113a)
    (h : 3 ≤ m+2) (s : Split m Unit) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), CCC P ∧ Uncollapsed P ∧
      boolean_realize_sentence (_root_.V (Value P)) (powerEq 0 (m+2)) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value P)) (powerEq m (m+2)) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value P)) (powerEq (m+1) (m+2)) = ⊤ ∧
      DefinesIdeal P h ∧ (Large.Inamdar23 → Large.Inamdar29 →
        ∀ δ, Large.Supercompact δ → base (m+1) < δ ∧ Large.Survives δ P) := by
  obtain ⟨P,r,u,cc,card,_,_,sat,pow,_,large⟩ := final_sentence rules club (by omega) s
  exact ⟨P,r,u,cc,card,pow 0 (by omega),pow m (by omega),pow (m+1) (by omega),
    defines_ideal cc h sat,large⟩

end Continuum.Preparation
end
