import Continuum.RaisedClosure
import Continuum.Generator

/-! # Forcing the generated sentence and the whole plateau from an arbitrary ground -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

open Template Template.Boolean

variable {F : Language.Matrix (Params (n+1))}
    {B : NodeAt (n+2) → Name (Batch.height (n+1)) P}
    {i x y d e w u c : Entry (n+1) P}

open Fol Large
open Values (Jech32 Jech615)
open Batch (Fact3Over AdjustedLevels height)

/-- The order is constructed separately for each n. The last conjunct records its
preservation consequence without requiring any large cardinal to construct it. -/
theorem force_sigma (n : ℕ) (h : 3 ≤ n) (cb : Jech32) (mc : Jech615)
    (rule : Fact3Over) (club : Jech113aOver) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
      AdjustedLevels R (n-1) ∧ DenseSize (width n) R ∧
      boolean_realize_sentence (_root_.V (Value R))
        (overH (n-1) (Unified.sigma n h)) = ⊤ ∧
      (∀ j < n, boolean_realize_sentence (_root_.V (Value R)) (powerEq j n) = ⊤) ∧
      (Fact3 → Inamdar23 → Inamdar29 → ∀ δ, Supercompact δ →
        Batch.height n < δ ∧ SupercompactAfter δ R) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨P,_,_,_,t,T,D,ne,Y,_,w,key,_⟩ :=
    Batch.Arrays.written_literals m (by omega) cb mc rule club
  exact ⟨D.Cond,_,ne,w.basis.levels,w.size,written_sigma w key h,w.plateau,
    fun r a b _ => w.large r a b⟩

theorem generated (n : ℕ) (h : 3 ≤ n) (cb : Jech32) (mc : Jech615)
    (rule : Fact3Over) (club : Jech113aOver) :
    ((Executable.generate n h).holds (Rel (Height.At (base n))) →
      ∀ j < n, (2 ^ ℵ_ (j : Ordinal.{0}) : Cardinal.{0}) = ℵ_ (n : Ordinal.{0})) ∧
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R),
      boolean_realize_sentence (_root_.V (Value R))
        (overH (n-1) (Executable.generate n h)) = ⊤ ∧
      ∀ j < n, boolean_realize_sentence (_root_.V (Value R)) (powerEq j n) = ⊤ := by
  obtain ⟨R,o,e,_,_,sat,pow,_⟩ := force_sigma n h cb mc rule club
  exact ⟨Executable.plateau n h,R,o,e,by rw [Executable.generate_eq]; exact sat,pow⟩

end Continuum.FiniteHeight.Raised
end
