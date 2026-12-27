import Mathlib.Order.CompleteBooleanAlgebra

/-!
Complete generation in the ambient Boolean algebra. No change of Boolean
universe is needed to compare a prefix, its continuation and the omitted product.
-/
namespace ContinuumChoice
open Set
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

structure Closed (D : Set B) : Prop where
  compl : ∀ {x}, x ∈ D → xᶜ ∈ D
  join : ∀ {s : Set B}, s ⊆ D → sSup s ∈ D

variable {D S T : Set B} {x y a : B}

theorem Closed.bot (h : Closed D) : (⊥ : B) ∈ D := by
  simpa using h.join (empty_subset D)

theorem Closed.top (h : Closed D) : (⊤ : B) ∈ D := by
  simpa using h.compl h.bot

theorem Closed.meet (h : Closed D) (hs : S ⊆ D) : sInf S ∈ D := by
  have h' : Compl.compl '' S ⊆ D := by
    rintro _ ⟨z,hz,rfl⟩
    exact h.compl (hs hz)
  simpa only [← compl_sInf', compl_compl] using h.compl (h.join h')

theorem Closed.sup (h : Closed D) (hx : x ∈ D) (hy : y ∈ D) : x ⊔ y ∈ D := by
  rw [← sSup_pair]
  exact h.join (insert_subset hx (singleton_subset_iff.mpr hy))

theorem Closed.inf (h : Closed D) (hx : x ∈ D) (hy : y ∈ D) : x ⊓ y ∈ D := by
  rw [← sInf_pair]
  exact h.meet (insert_subset hx (singleton_subset_iff.mpr hy))

theorem Closed.indexed {ι : Sort*} (h : Closed D) {f : ι → B}
    (hf : ∀ i, f i ∈ D) : (⨆ i, f i) ∈ D :=
  h.join (range_subset_iff.mpr hf)

def hull (S : Set B) : Set B := {x | ∀ D, Closed D → S ⊆ D → x ∈ D}

theorem hull_closed (S : Set B) : Closed (hull S) where
  compl hx D h hs := h.compl (hx D h hs)
  join hs D h ht := h.join fun _ hx => hs hx D h ht

theorem into_hull : S ⊆ hull S := fun _ hx _ _ hs => hs hx

theorem hull_le (h : Closed D) (hs : S ⊆ D) : hull S ⊆ D :=
  fun _ hx => hx D h hs

theorem hull_mono (h : S ⊆ T) : hull S ⊆ hull T :=
  hull_le (hull_closed _) (h.trans into_hull)

theorem hull_eq (h : Closed D) : hull D = D :=
  Subset.antisymm (hull_le h Subset.rfl) into_hull

def cut (D : Set B) (a : B) : Set B := {x | a ⊓ x ∈ D}

theorem Closed.cut (h : Closed D) (ha : a ∈ D) : Closed (ContinuumChoice.cut D a) where
  compl := by
    intro z hz
    change a ⊓ z ∈ D at hz
    change a ⊓ zᶜ ∈ D
    have eq : a ⊓ (a ⊓ z)ᶜ = a ⊓ zᶜ := by
      rw [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
    exact eq ▸ h.inf ha (h.compl hz)
  join := by
    intro s hs
    change a ⊓ sSup s ∈ D
    rw [inf_sSup_eq]
    exact h.indexed fun z => h.indexed fun hz => hs hz

theorem Closed.le_cut (h : Closed D) (ha : a ∈ D) : D ⊆ ContinuumChoice.cut D a :=
  fun _ hz => h.inf ha hz

theorem hull_cut (h : Closed D) (ha : a ∈ D) (hs : S ⊆ cut D a) :
    hull S ⊆ cut D a :=
  hull_le (h.cut ha) hs

noncomputable def cover (D : Set B) (x : B) := sInf {z ∈ D | x ≤ z}

theorem Closed.cover_mem (h : Closed D) (x : B) : cover D x ∈ D :=
  h.meet fun _ hz => hz.1

theorem le_cover (D : Set B) (x : B) : x ≤ cover D x :=
  le_sInf fun _ hz => hz.2

theorem cover_le (hy : y ∈ D) (hxy : x ≤ y) : cover D x ≤ y :=
  sInf_le (show y ∈ {z ∈ D | x ≤ z} from ⟨hy,hxy⟩)

theorem project_dense {ι : Type*} (h : Closed D) {f : ι → B}
    (dense : ∀ x : B, x ≠ ⊥ → ∃ i, f i ≠ ⊥ ∧ f i ≤ x) :
    ∃ g : ι → B, (∀ i, g i ∈ D) ∧ ∀ x ∈ D, x ≠ ⊥ → ∃ i, g i ≠ ⊥ ∧ g i ≤ x := by
  refine ⟨fun i => cover D (f i),fun i => h.cover_mem _,?_⟩
  intro z hz ne
  obtain ⟨i,hi,le⟩ := dense z ne
  exact ⟨i, fun e => hi (bot_unique ((le_cover D (f i)).trans e.le)),cover_le hz le⟩

end ContinuumChoice
