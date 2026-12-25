module

public import Continuum.Collapse
public import Continuum.Packing

/-! # The total surjection from P(K) to H(K⁺) -/

@[expose] public section
namespace Continuum.FiniteHeight.Pointed
open Cardinal Ordinal

variable {m : ℕ}

noncomputable def pairs (m : ℕ) : Packing.Block (base m) (Points m × Points m) :=
  let c := Packing.coord (aleph0_le_aleph (m : Ordinal.{0}))
  c.pair c

theorem rank_onto : Function.Surjective (pairs m).rank := by
  intro i
  have bound : (base m).ord ≤ Ordinal.type (pairs m).earlier := by
    rw [ord_le,card_type,mk_prod,Cardinal.lift_id,mk_ord_toType,
      mul_eq_self (aleph0_le_aleph _)]
  obtain ⟨z,h⟩ := typein_surj (pairs m).earlier
    ((Continuum.Index.rank_lt i).trans_le bound)
  exact ⟨z,Continuum.Index.rank_inj (((pairs m).rank_eq z).trans h)⟩

noncomputable def relation (s : Set (Points m)) (i j : Points m) :=
  (pairs m).rank (i,j) ∈ s

theorem relation_onto : Function.Surjective (relation (m := m)) := by
  intro R
  let s := (pairs m).rank '' {z | R z.1 z.2}
  refine ⟨s,funext fun i => funext fun j => propext ?_⟩
  exact (pairs m).rank.injective.mem_set_image

noncomputable def origin (m) : Points m :=
  Continuum.Index.ofOrd 0 (ord_pos.mpr (aleph_pos _))

theorem origin_empty : (point (origin m)).val = ∅ := by
  change (Continuum.Index.rank (origin m)).toZFSet = _
  rw [origin,Continuum.Index.rank_ofOrd,Ordinal.toZFSet_zero]

def Bad (R : Points m → Points m → Prop) :=
  (∃ i j, i ≠ j ∧ ∀ z, R z i ↔ R z j) ∨
  ∃ g : ℕ → Points m, ∀ n, R (g (n+1)) (g n)

theorem bad_iff (R : Points m → Points m → Prop) :
    Bad R ↔ ¬ (Extensional R ∧ WellFounded R) := by
  rw [not_and_or,wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff]
  apply or_congr
  · simp only [Extensional, not_forall, exists_prop]
    exact exists_congr fun _ => exists_congr fun _ => and_comm
  · exact ⟨fun ⟨g,h⟩ => ⟨⟨g,h⟩⟩, fun ⟨⟨g,h⟩⟩ => ⟨g,h⟩⟩

def Output (s : Set (Points m)) (x : V m) : Prop :=
  (∃ f, Collapse (relation s) f ∧ Function.Injective f ∧ f (origin m) = x) ∨
  (Bad (relation s) ∧ x.val = ∅)

theorem total (s : Set (Points m)) : ∃! x, Output s x := by
  by_cases h : Extensional (relation s) ∧ WellFounded (relation s)
  · obtain ⟨f,hf⟩ := collapse_exists h.2
    refine ⟨_,Or.inl ⟨f,hf,hf.inj h.1,rfl⟩,?_⟩
    rintro x (⟨g,hg,_,rfl⟩|⟨bad,_⟩)
    · exact congrFun (hg.unique hf) _
    · exact ((bad_iff _).mp bad h).elim
  · refine ⟨point (origin m),Or.inr ⟨(bad_iff _).mpr h,origin_empty⟩,?_⟩
    rintro x (⟨g,hg,inj,_⟩|⟨_,empty⟩)
    · exact (h ⟨hg.extensional inj,hg.wellFounded⟩).elim
    · exact Subtype.ext (empty.trans origin_empty.symm)

noncomputable def value (s : Set (Points m)) := (total s).exists.choose

theorem output_iff (s : Set (Points m)) (x : V m) : Output s x ↔ value s = x :=
  ⟨fun h => (total s).unique (total s).exists.choose_spec h,
    fun e => e ▸ (total s).exists.choose_spec⟩

theorem value_onto : Function.Surjective (value (m := m)) := by
  intro x
  obtain ⟨R,f,h,inj,e⟩ := present x (origin m)
  obtain ⟨s,rfl⟩ := relation_onto R
  exact ⟨s,(output_iff _ _).mp (.inl ⟨_,h,inj,e⟩)⟩

noncomputable def listing {F : Language.Matrix (Template.Params m)}
    (e : Template.Enumeration F) : Listing m (V m) where
  atPos := value ∘ e.values
  onto := value_onto.comp e.onto
  large := by
    obtain ⟨f⟩ := e.listing.large
    exact ⟨f.trans e.catalog.encode⟩

end Continuum.FiniteHeight.Pointed
