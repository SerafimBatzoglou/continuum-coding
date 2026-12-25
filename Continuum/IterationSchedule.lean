module

public import Continuum.IterationCodes
public import Continuum.IterationProduct

/-! # Schedule all subsets and their stationarity bits in the same iteration -/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Cardinal Set Value BooleanTest ListName

variable {P I : Type} [Preorder P] [LinearOrder I] {T : Trees P I} {ρ τ : Cardinal.{0}}

theorem Plan.prefix_cc (D : Plan T) {A : Set I} (init : IsLowerSet A)
    (cc : ChainCondition ρ D.Cond) : ChainCondition ρ (D.Prefix A) := by
  intro f
  obtain ⟨i,j,ne,r,l,m⟩ := cc (D.includeStage A ∘ f)
  exact ⟨i,j,ne,(D.restrictTo init).proj r,Raw.restrict_le l (f i).property.2,
    Raw.restrict_le m (f j).property.2⟩

theorem Plan.prefix_ccc (D : Plan T) {A : Set I} (init : IsLowerSet A)
    (ccc : CCC D.Cond) : CCC (D.Prefix A) :=
  ChainCondition.ccc_iff.mp (D.prefix_cc init (ChainCondition.ccc_iff.mpr ccc))

namespace Blocks
open StationaryName

abbrev Coord (ρ τ : Cardinal.{0}) := Index τ ×ₗ WithTop (Index ρ)

def block (i : Coord ρ τ) : Index τ := (ofLex i).1

def digit (i : Coord ρ τ) : Option (Index ρ) := (ofLex i).2

def slot (b : Index τ) (k : Option (Index ρ)) : Coord ρ τ := toLex (b,k)

theorem size (inf : ℵ₀ ≤ τ) (le : ρ ≤ τ) : #(Coord ρ τ) ≤ τ := by
  rw [show #(Coord ρ τ) = #(Index τ × WithTop (Index ρ)) from mk_congr ofLex]
  exact prod inf (mk_ord_toType _).le (option inf ((mk_ord_toType _).le.trans le))

def past (ρ : Cardinal.{0}) (b : Index τ) := before (block (ρ := ρ)) b

theorem earlier (i : Coord ρ τ) : past ρ (block i) ⊆ Iio i :=
  fun _ h => Prod.Lex.left _ _ h

theorem initial (ρ : Cardinal.{0}) (b : Index τ) : IsLowerSet (past ρ b) := by
  intro j k l m
  have le : block k ≤ block j := by
    rcases (Prod.Lex.toLex_le_toLex (x := ofLex k) (y := ofLex j)).mp l with h|h
    · exact h.le
    · exact h.1.le
  exact le.trans_lt m

def bit {R : Type} [Preorder R] (x : Name ρ R) : Option (Index ρ) → Value R
  | some k => x k
  | none => StationaryName.tag x

variable {U : Trees P (Coord ρ τ)}

def Entries (D : Plan U) :=
  ∀ b : Index τ, Name ρ (D.Prefix (past ρ b))

def full {D : Plan U} (X : Entries D) (b : Index τ) : Name ρ D.Cond :=
  fun k => pull (D.restrictTo (initial ρ b)) (X b k)

/-- Names are chosen before any coordinate of the block, and the
full Boolean subset values range over every name, including new names
depending on earlier stages of the same iteration. -/
structure Writes (D : Plan U) (X : Entries D) : Prop where
  choices : ∀ b k, D.sideValue (slot b k) =
    pull (D.restrictTo (initial ρ b)) (bit (X b) k)
  onto : Function.Surjective (full X)

theorem schedule_bound (reg : RegularHeight τ) (inf : ℵ₀ ≤ ρ) (lt : ρ < τ)
    (pow : τ ^ ρ = τ) (small : #P ≤ τ) (U : Trees P (Coord ρ τ))
    (cc : ∀ D : Plan U, ∀ t : Set D.Cond, t.Pairwise Incompatible → #t ≤ ρ) :
    ∃ D : Plan U, ∃ X : Entries D, Writes D X := by
  have ub : ℵ₁ ≤ τ := by rw [← succ_aleph0]; exact Order.succ_le_iff.mpr reg.unct
  obtain ⟨book,late⟩ := ListName.schedule ub lt.le pow small (size reg.unct.le lt.le)
  let cut := fun i : Coord ρ τ => past ρ (block i)
  let step (i : Coord ρ τ) (S : Rules U) := bit ((book (block i)).read S (cut i)) (digit i)
  obtain ⟨D,eq⟩ := choose_names U cut earlier (fun i => initial _ _) step
  let X : Entries D := fun b => (book b).read (prior D.terms (past ρ b)) (past ρ b)
  refine ⟨D,X,fun b k => eq (slot b k),?_⟩
  intro x
  obtain ⟨w,a,h⟩ := cover_bound reg inf lt block (cc D) x
  obtain ⟨b,ba,e⟩ := late w a
  refine ⟨b,?_⟩
  funext k
  unfold full X
  rw [e]
  exact h b ba (initial ρ b) k

theorem schedule (reg : RegularHeight τ) (inf : ℵ₀ ≤ ρ) (lt : ρ < τ)
    (pow : τ ^ ρ = τ) (small : #P ≤ τ) (U : Trees P (Coord ρ τ))
    (cc : ∀ D : Plan U, CCC D.Cond) :
    ∃ D : Plan U, ∃ X : Entries D, Writes D X :=
  schedule_bound reg inf lt pow small U
    (fun D t h => (mk_le_aleph0_iff.mpr (cc D t h).to_subtype).trans inf)

namespace Writes
variable {D : Plan U} {X : Entries D}

theorem side (h : Writes D X) (b : Index τ) (k : Option (Index ρ)) :
    D.sideValue (slot b k) = bit (full X b) k := by
  rw [h.choices]
  cases k with
  | some => rfl
  | none => exact pull_tag _ _

theorem digit_iff (h : Writes D X) (b : Index τ) (k : Index ρ)
    (p : D.Cond) (m : slot b (some k) ∈ p.val.supp) :
    p.val.side (slot b (some k)) = true ↔ (full X b k).atCond p := by
  rw [← D.supports m,h.side]
  rfl

theorem tag_iff (h : Writes D X) (club : Jech113a) (reg : RegularHeight ρ)
    (ccc : CCC D.Cond) (b : Index τ) (p : D.Cond) :
    (D.sideValue (slot b none)).atCond p ↔ StationaryAt (full X b) p := by
  rw [h.side]
  exact StationaryName.tag_iff club reg ccc _ _

theorem saved (h : Writes D X) (club : Jech113a) (reg : RegularHeight ρ)
    (ccc : CCC D.Cond) (b : Index τ) (p : D.Cond) :
    (D.sideValue (slot b none)).atCond p ↔
      StationaryAt (X b) ((D.restrictTo (initial ρ b)).proj p) := by
  rw [h.choices]
  exact StationaryName.tag_iff club reg (D.prefix_ccc (initial ρ b) ccc) _ _

theorem negative (h : Writes D X) (club : Jech113a) (reg : RegularHeight ρ)
    (ccc : CCC D.Cond) (b : Index τ) (p : D.Cond) :
    ((D.sideValue (slot b none))ᶜ).atCond p ↔
      ∀ q ≤ p, ¬ StationaryAt (full X b) q := by
  change (∀ q ≤ p, ¬ (D.sideValue (slot b none)).atCond q) ↔ _
  simp only [h.tag_iff club reg ccc]

end Writes
end Blocks
end Continuum.Iteration
end
