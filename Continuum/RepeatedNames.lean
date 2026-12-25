import Continuum.LocalBooks

/-! # Repeating each book cofinally often even when the adjustment collapses its size -/

noncomputable section
namespace Continuum.Preparation.Batch.Schedule
open Cardinal Set Value BooleanTest StationaryName
open Iteration (Plan Code Raw Trees Rules Stage ListName prior prior_eq)
open Iteration.ListName (code_size before)
open Iteration.Final (Same)
open BooleanTest.Game (left_at right_at pick_at)
variable {P I : Type} [Preorder P] {κ μ τ ρ : Cardinal.{0}} {Y : Type}
  {S : Set P} {T : Trees P I}

theorem repeatIndex (inf : ℵ₀ ≤ ρ) :
    ∃ f : Index ρ → Index ρ, ∀ i a, ∃ b ≥ a, f b = i := by
  let A := Packing.coord inf
  let e := (A.pair A).rank
  let f := Function.extend e Prod.fst id
  refine ⟨f,?_⟩
  intro i a
  have ex : ∃ j, a ≤ e (i,j) := by
    by_contra! lt
    let g : Index ρ → Iio a := fun j => ⟨e (i,j),lt j⟩
    have inj : Function.Injective g := fun _ _ eq =>
      congrArg Prod.snd (e.injective (congrArg Subtype.val eq))
    exact (Index.small a).not_ge ((mk_ord_toType _).ge.trans (mk_le_of_injective inj))
  obtain ⟨j,l⟩ := ex
  exact ⟨_,l,e.injective.extend_apply _ _ _⟩

variable [LinearOrder I]

def projection (R : Rules T) (A : Set I) : Projection (Iteration.Stage R A) P where
  proj p := p.val.base
  mono _ _ h := h.1
  lift p q l := by
    have h := Raw.strengthen l
    exact ⟨⟨_,p.property.1.shrink h Subset.rfl,p.property.2⟩,h,le_rfl⟩

def decode (H : Hits P ρ (Word κ μ S I)) (i : Index ρ) (R : Rules T) (A : Set I) :
    Name κ (Iteration.Stage R A) :=
  fun k => (H.transfer (projection R A)).select (fun w => read w R A k) i

open Iteration.Blocks (Entries full Coord past initial earlier digit block slot)
open Iteration.Final (row)

structure Recorded {T : Trees P (Coord κ ρ)} (D : Plan T) (Y : Entries D) : Prop where
  prefix_value : ∀ b k, D.sideValue (slot b k) =
    pull (D.restrictTo (initial κ b)) (row (Y b) (internalTag (Y b)) k)
  onto : ∀ (x : Name κ D.Cond) p, ∃ q ≤ p, ∃ b, ∀ k, Same q (full Y b k) (x k)

theorem schedule (inf : ℵ₀ ≤ μ) (reg : RegularHeight ρ) (l : κ ≤ μ) (lt : μ < ρ)
    (dense : ∀ p, ∃ q ∈ S, q ≤ p) (T : Trees P (Coord κ ρ))
    (H : Hits P ρ (Word κ μ S (Coord κ ρ))) (cap : ∀ D : Plan T, CollectsAt μ D.Cond) :
    ∃ D : Plan T, ∃ Y : Entries D, Recorded D Y := by
  obtain ⟨f,late⟩ := repeatIndex reg.unct.le
  let cut := fun i : Coord κ ρ => past κ (block i)
  let step (i : Coord κ ρ) (R : Rules T) :=
    let Y := decode H (f (block i)) R (cut i)
    row Y (internalTag Y) (digit i)
  obtain ⟨D,eq⟩ := Iteration.choose_names T cut earlier (fun _ => initial _ _) step
  let Y : Entries D := fun b => decode H (f b) (prior D.terms (past κ b)) (past κ b)
  refine ⟨D,Y,fun b k => eq (slot b k),?_⟩
  intro x p
  obtain ⟨q,d,w,a,g⟩ := cover inf reg l lt dense block (cap D) x p
  obtain ⟨z,e,i,v⟩ := H.onto w (D.initial.proj q)
  obtain ⟨u,k,m⟩ := D.initial.lift q z e
  obtain ⟨b,ba,h⟩ := late i a
  refine ⟨u,k.trans d,b,?_⟩
  intro j r o
  have n := g b ba (initial κ b) j r (o.trans k)
  let σ := D.restrictTo (initial κ b)
  have val : (H.R (f b) w).atCond (σ.proj r).val.base := by
    rw [h]
    exact Value.down _ ((D.initial.mono o).trans m) v
  exact ((H.transfer (D.baseMap (past κ b))).eval (p := σ.proj r)
    (i := f b) (x := w) val (fun t => read t (prior D.terms (past κ b)) (past κ b) j)).trans n

end Continuum.Preparation.Batch.Schedule
end
