import Continuum.MovingExclusion

/-! # Exact key tests on the full order including the tower and all named tree choices -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt Combined FinitePart)
open Iteration.Final (Output K Address length)
open StationaryName
variable {G : Arithmetic (base 0) (base 1)}
    {U : Stems m 1 P} {X : Cells 1 P} {W : Cells m P}

open Iteration.Prescribe Colors
open FiniteHeight.Tower.Syntax (first_eq)
variable {H : Type} [Preorder H]

theorem second_eq : base 2 = ℵ_ 2 := by simp [base]

theorem Bottom.fixes {L : LabelsAt P Addresses} {t : TreesAt G U}
    (D : Plan (Program t L)) :
    FixedHead (X := Output m × ℕ) (Y := Address m) (L := L) (start D) (onAll D.levels) := by
  intro γ a
  apply (D.projection γ).determine
  intro p s g
  change ((D.projection γ).read _).atCond p ↔ _
  rw [(D.projection γ).test g]
  have eq : s.1 = p.val.base := g.1
  change (cone a).atCond (s.1.1.first) ↔ (cone a).atCond (p.val.base.1.first)
  rw [eq]

theorem Bottom.tests (z : Layer W G X U) (l : 2 ≤ m) (A : Arithmetic (base 1) (base 2))
    {π : Projection P ArrayOrder} (B : ArrayFactor π H)
    (D : Plan (Program z.current (keyLabels π X))) :
    KeyTests (pullCells (start D) X) := by
  have ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁ := by
    simpa only [FiniteHeight.base0,first_eq] using G.exp
  have fac := z.factor.below _ (mono l) (regular 1)
  have cl := z.closed
  have cc := quotient cl D
  rw [first_eq] at cl cc
  rw [second_eq] at fac
  rw [first_eq,second_eq] at A
  intro j b
  exact le_antisymm (key_upper cl cc A fac B ch (fixes D) j b) (positive ch π D j b)

namespace Split

variable (l : 2 ≤ m) (B : Arithmetic (base 0) (base 1)) (Y : Cells 2 P) (T : Stems m 2 P)
    {J : Arithmetic (base 1) (base 2)}

def array : Projection (Order l B Y T) ArrayOrder := PickOrder.extra

def factorization (z : Layer W J Y T) :
    ArrayFactor (array l B Y T) (Descent.Order l B Y T) := by
  have h := Descent.steps l B Y T z.current z.closed
  have cl := h.2.1
  have fac : Factors (base 2) (Descent.Order l B Y T) :=
    ⟨P,_,Descent.prior l B Y T,z.closed,h.2.2.1⟩
  refine ⟨before l B Y T,?_,?_, fun q b => ⟨PickOrder.pack (q,b),le_rfl,?_⟩⟩
  · rw [← first_eq]; exact cl
  · rw [← second_eq]; exact fac
  exact fun r k d => PickOrder.unpack_le.mp ⟨k,d⟩

end Split

end Continuum.Preparation
end
