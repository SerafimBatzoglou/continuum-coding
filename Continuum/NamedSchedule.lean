import Continuum.RelativeClubs

/-! # Scheduling the subset and its internal stationarity bit at each block prefix -/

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

structure Recorded (D : Plan (Program t L)) (F : Entries D) : Prop where
  prefix_value : ∀ b k, D.sideValue (slot b k) =
    pull (D.restrictTo (initial (K m) b)) (row (F b) (internalTag (F b)) k)
  onto : Function.Surjective (full F)

theorem schedule (z : Layer W G X U) (l : 2 ≤ m) (high : 2 ^ base m = base (m+1))
    (L : LabelsAt P Addresses) :
    ∃ D : Plan (Program z.current L), ∃ F : Entries D, Recorded D F := by
  have ub := FiniteHeight.Tower.Syntax.first_eq.ge.trans (mono (show 1 ≤ m+1 by omega))
  have lt : K m < length m := strict (Nat.lt_succ_self _)
  obtain ⟨book,late⟩ := ListName.schedule ub lt.le (large_power high) (base_bound l z.size L)
    (Iteration.Blocks.size (inf _) lt.le)
  let cut := fun i : Address m => past (K m) (block i)
  let step (i : Address m) (S : Rules (Program z.current L)) :=
    let Y := (book (block i)).read S (cut i)
    row Y (internalTag Y) (digit i)
  obtain ⟨D,eq⟩ := choose_names (Program z.current L) cut earlier (fun i => initial _ _) step
  let F : Entries D := fun b =>
    (book b).read (Iteration.prior D.terms (past (K m) b)) (past (K m) b)
  refine ⟨D,F,fun b k => eq (slot b k),?_⟩
  intro x
  obtain ⟨w,a,h⟩ := ListName.cover_bound (regular m) (inf _) lt block (cap z D) x
  obtain ⟨b,ba,e⟩ := late w a
  refine ⟨b,?_⟩
  funext k
  unfold full F
  rw [e]
  exact h b ba (initial (K m) b) k

theorem onto (D : Plan (Program t L)) : Function.Surjective (start D).proj :=
  fun p => ⟨D.start (⟨p,⊤⟩,⊤),rfl⟩

theorem side (rule : Jech113aOver) (z : Layer W G X U) (l : 2 ≤ m)
    {D : Plan (Program z.current L)} {F : Entries D} (w : Recorded D F)
    (b : Output m) (k : Option (Points m)) :
    D.sideValue (slot b k) = row (full F b) (internalTag (full F b)) k := by
  rw [w.prefix_value]
  cases k with
  | some => rfl
  | none =>
    have _ := nonempty_of_closed (inf _) z.closed
    have reg := regK l
    have cc := widen_quotient G.high reg (mono (show 1 ≤ m by omega)) z.closed (quotient z.closed D)
    exact prefix_tag rule reg (z.factor.points _ reg) (start D) (onto D) cc
      (D.restrictTo (initial (K m) b)) (compose (D.baseMap _) (head L _)) (fun _ => rfl) (F b)

end Bottom
end Continuum.Preparation
end
