import Continuum.NamedBijections

/-! # The full interval of table addresses after the collapses -/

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
variable {a : I} {b : J}


open FiniteHeight.Values (EmbedsRange Jech32)

/-- Even when the interval has been collapsed, the first occurrence
of each value gives the injection in the reverse direction. -/
theorem Hits.embeds [Nonempty P] (H : Hits P κ I) (Y : I → Obj P)
    (sep : FiniteHeight.Values.Separated p Y) :
    EmbedsRange p Y (fun i a => H.first a i) := by
  refine ⟨fun i => (some_at ..).mpr fun q _ => H.first_onto i q,?_⟩
  intro i j u v q l x y
  constructor
  · intro e
    obtain rfl := sep i j q l e
    exact H.first_unique x y
  · rintro rfl
    obtain rfl := H.single u i j q x.1 y.1
    exact eq_refl _ _

/-- Addresses use the successor as computed after adjustment. -/
abbrev Address (κ μ : Cardinal.{0}) := {b : Index μ // κ.ord ≤ Index.rank b}

def initialEmbedding (b : Address κ μ) : Index κ ↪ Iio b.val where
  toFun i := ⟨Index.ofOrd (Index.rank i) ((Index.rank_lt i).trans_le
    (b.property.trans (Index.rank_lt b.val).le)),Index.rank_lt_rank.mp
      (by rw [Index.rank_ofOrd]; exact (Index.rank_lt i).trans_le b.property)⟩
  inj' := by
    intro i j e
    apply Index.rank_inj
    have h := congrArg (fun t : Iio b.val => Index.rank t.val) e
    simpa only [Index.rank_ofOrd] using h

variable [Nonempty P]

theorem enumerate_address (cb : Jech32) (b : Address κ μ) (h : Hits P κ (Iio b.val)) :
    ∃ E : Index κ → Iio b.val → Value P, ∀ p, BijAt p E := by
  let Y (j : Iio b.val) := slot P j.val
  have sep (p : P) : FiniteHeight.Values.Separated p Y :=
    fun _ _ _ _ e => Subtype.ext (slot_eq e)
  let f := initialEmbedding b
  apply choose_bijection
  intro p
  obtain ⟨q,l,g,inj,eq⟩ := cb p Y (fun i => Y (f i)) (fun j a => h.first a j)
    (fun _ _ q l e => f.injective (sep p _ _ q l e))
    (fun i => family_entry Y (f i) p) (h.embeds Y (sep p)) p le_rfl
  refine ⟨q,l,fun i j => g i =ᴮ Y j,?_,?_,?_⟩
  · intro i
    exact (some_at ..).mpr ((family_mem ..).mp
      (mem_subst (eq_refl _ _) eq (family_entry g i q)))
  · intro j
    have m := mem_subst (eq_refl _ _) (eq_flip eq) (family_entry Y j q)
    apply (some_at ..).mpr
    intro r k
    obtain ⟨s,d,i,e⟩ := (family_mem ..).mp m r k
    exact ⟨s,d,i,eq_flip e⟩
  · intro r d i k j t x y
    constructor
    · rintro rfl
      exact sep q j t r d (eq_trans (eq_flip x) y)
    · rintro rfl
      exact inj i k r d (eq_trans x (eq_flip y))

theorem AdjustedLevels.enumerations (s : AdjustedLevels P n) (cb : Jech32) (l : i ≤ n) :
    ∃ E : ∀ b : Address (height i) (height (i+1)), Index (height i) → Iio b.val → Value P,
      ∀ b p, BijAt p (E b) := by
  have each (b : Address (height i) (height (i+1))) := enumerate_address cb b
    (Classical.choice (s.collapsed i l _ (Order.lt_succ_iff.mp (Index.small b.val))))
  exact Classical.axiomOfChoice each

end Continuum.Preparation.Batch
end
