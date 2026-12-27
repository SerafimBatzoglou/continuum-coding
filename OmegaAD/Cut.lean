import OmegaAD.Single
import Moore.HullAmbient

/-! Stationarily many cuts for arbitrary additional operations. The
rules are on finite lists of objects and return countable sets. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum Cardinal Moore.Iteration.Skolem Set
variable {A : Type}

theorem cuts (tag : I → A) (inj : Function.Injective tag) (g : Rule A)
    {S : Bits} (st : Stationary S) :
    ∃ δ ∈ S, δ ∈ limits ∧ ∃ M : Set A, M.Countable ∧ Closed g M ∧
      ∀ a, tag a ∈ M ↔ a < δ := by
  let H (a : I) := hull g (tag '' Iio a)
  have sm (a) : (H a).Countable :=
    Moore.Iteration.Skolem.countable g ((countable_coe_iff.mp (mu_initial a)).image _)
  have up : Monotone H := fun _ _ l => hull_mono g (image_mono (Iio_subset_Iio l))
  choose f hf using fun a => smallBound
    ((mk_le_aleph0_iff.mpr ((sm a).preimage inj).to_subtype).trans_lt aleph0_lt_aleph_one)
    (fun x : tag ⁻¹' H a => x.val)
  obtain ⟨δ,⟨c,l⟩,t⟩ := st _ ((regular_mu.closed_points f).inter regular_mu.cof_ne limits_club)
  let M := ⋃ a : Iio δ, H a.val
  let _ : Countable (Iio δ) := mu_initial δ
  refine ⟨δ,t,l,M,countable_iUnion (fun a => sm a.val),?_,?_⟩
  · intro L h
    have bound (L : List A) (k : ∀ x ∈ L, x ∈ M) :
        ∃ a : Iio δ, ∀ x ∈ L, x ∈ H a.val := by
      induction L with
      | nil => exact ⟨⟨_,l.1⟩,by simp⟩
      | cons x L ih =>
        obtain ⟨a,y⟩ := mem_iUnion.mp (k x (by simp))
        obtain ⟨b,z⟩ := ih (fun u m => k u (List.mem_cons_of_mem _ m))
        refine ⟨⟨max a.val b.val,max_lt (show a.val < δ from a.property) b.property⟩,?_⟩
        intro u m
        rcases List.mem_cons.mp m with rfl|m
        · exact up (le_max_left ..) y
        · exact up (le_max_right ..) (z _ m)
    obtain ⟨a,y⟩ := bound L h
    exact (closed_hull g _ L y).trans (subset_iUnion (fun a : Iio δ => H a.val) a)
  · intro a
    constructor
    · intro m
      obtain ⟨i,e⟩ := mem_iUnion.mp m
      exact (hf _ ⟨a,e⟩).trans (c _ i.property)
    · intro e
      exact mem_iUnion.mpr ⟨⟨_,l.2 a e⟩,contains g _ (mem_image_of_mem _ (inc_higher a))⟩

end OmegaAD.Spec
