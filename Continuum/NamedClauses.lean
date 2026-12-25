import Continuum.InternalClauses
import Continuum.NamedReals

/-! # Internal stationarity and all names for the subset at a recorded block -/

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

namespace Bottom
open Iteration (Rules ListName choose_names)
open Iteration.Blocks (Entries full slot block digit initial earlier past)
open Iteration.Final (regK row Same)
variable {L : LabelsAt P Addresses} {t : TreesAt G U}
    {D : Plan (Program t L)}

open FiniteHeight.Tower.Syntax (mu)
variable {n : ℕ} {T : Stems (n+1) 1 P} {Y : Cells (n+1) P}

def KeyTests (X : Cells 1 P) :=
  ∀ j b, BooleanTest.Eval.test P (mu (FiniteHeight.Tower.tag (j,b))) = lit (keyName X j) b

theorem read (rule : Jech113aOver) (z : Layer Y G X T) (l : 2 ≤ n+1)
    {D : Plan (Program z.current L)} {F : Entries D} (w : Recorded D F)
    (tests : KeyTests (pullCells (start D) X))
    (j : Output (n+1)) (B : Name (base (n+1)) D.Cond) (d : Value D.Cond) (p : D.Cond) :
    (graph D.Cond j B d).atCond p ↔
      (∀ i, Same p (B i) (full F j i)) ∧ Same p d (internalTag (full F j)) := by
  rw [decode z D tests]
  simp only [all_at,side rule z l w,Iteration.Final.reads_iff]
  exact ⟨fun h => ⟨fun i => h (some i),h none⟩,fun h k => by
    cases k with
    | none => exact h.2
    | some i => exact h.1 i⟩

end Bottom

namespace Bottom
open Iteration.Blocks (Entries full)
open Iteration.Final (Same)
variable {L : LabelsAt P Addresses} {n : ℕ} {T : Stems (n+1) 1 P} {Y : Cells (n+1) P}

theorem clauses (rule : Jech113aOver) (z : Layer Y G X T) (l : 2 ≤ n+1)
    {D : Plan (Program z.current L)} {F : Entries D} (w : Recorded D F)
    (tests : KeyTests (pullCells (start D) X)) :
    NamedClauses n D.Cond := by
  have r := read rule z l w tests
  have h (j) : graph D.Cond j (full F j) (internalTag (full F j)) = ⊤ :=
    top_unique fun p _ => (r ..).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  constructor
  · intro C
    obtain ⟨a,k⟩ := fresh z D C
    exact ⟨real D a,k⟩
  · exact fun j => ⟨_,_,h j⟩
  · intro B
    obtain ⟨j,rfl⟩ := w.onto B
    exact ⟨j,_,h j⟩
  · intro j B C d e p m a
    obtain ⟨v,f⟩ := (r ..).mp m
    obtain ⟨u,g⟩ := (r ..).mp a
    exact ⟨fun i q k => (v i q k).trans (u i q k).symm,
      fun q k => (f q k).trans (g q k).symm⟩
  · intro j B p m
    obtain ⟨v,f⟩ := (r ..).mp m
    exact (tag_congr v p le_rfl).mpr ((f p le_rfl).mp trivial)
  · intro j B p m q k a
    obtain ⟨v,f⟩ := (r ..).mp m
    exact (f q k).mpr ((tag_congr v q k).mp a)

end Bottom
end Continuum.Preparation
end
