import Continuum.AdjustedLabels

/-! # From an arbitrary ground to the single scheduled order with its actual key labels -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}


open Set

open Fol TableOrder
open Grove (Levels bits moveTree)
open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
variable {m : ℕ}

variable {k : ℕ}

open Iteration.Prescribe (compose_cc)

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt)
open Iteration.Blocks (Coord block digit slot past initial earlier)
open Bottom (Base head)
local notation "λ₁" => height (m+2)
local notation "K₁" => height (m+1)
variable {V : Type}

open Iteration.Blocks (Entries)
open Large

theorem construction (m : ℕ) (cb : Jech32) (mc : Jech615) (rule : Fact3Over)
    (club : Jech113aOver) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P) (_ : Nonempty (Arrays.Order P Arrays.Data))
      (t : Rows m (Arrays.Order P Arrays.Data))
      (T : Iteration.Trees (FinalBase m (Arrays.codes (Arrays.array P) t)) (Places m))
      (D : Plan T) (_ : Nonempty D.Cond) (Y : Entries D),
      t.Done 0 ∧ Written t D Y ∧
      ∃ (A : Type) (_ : Preorder A) (_ : Nonempty A) (π : Projection (Arrays.Order P Arrays.Data) A),
        Iterated (m+2) A ∧ Function.Surjective π.proj ∧
        π.QuotientCC (height (m+2)) ∧ KeepsOver (compose (priorPlan D) π) := by
  obtain ⟨Q,ord,ne,non,r,_,h,_,⟨A,o,u,π,it,g,c,k⟩,_⟩ := Arrays.first m cb mc rule
  obtain ⟨T,D,e,Y,w⟩ := h.finish cb rule club (Arrays.vertex_bound m)
    (Arrays.codes (Arrays.array Q) _)
  exact ⟨Q,ord,ne,non,_,T,D,e,Y,h,w,A,o,u,π,it,g,c,fun κ l p a =>
    w.survives κ l p (k κ l _ a)⟩

theorem force_plateau (n : ℕ) (h : 3 ≤ n) (cb : Jech32) (mc : Jech615)
    (rule : Fact3Over) (club : Jech113aOver) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
      AdjustedLevels R (n-1) ∧ DenseSize (width n) R ∧
      (∀ j < n, boolean_realize_sentence (_root_.V (Value R)) (powerEq j n) = ⊤) ∧
      (Fact3 → Inamdar23 → Inamdar29 → ∀ δ, Supercompact δ →
        height n < δ ∧ SupercompactAfter δ R) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨P,_,_,_,t,T,D,ne,Y,_,w,_⟩ := construction m cb mc rule club
  exact ⟨D.Cond,_,ne,w.basis.levels,w.size,w.plateau,fun r a b _ => w.large r a b⟩

end Continuum.Preparation.Batch
end
