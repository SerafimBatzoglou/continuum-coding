import OmegaAD.Batch

noncomputable section
namespace OmegaAD.Spec.Model
open Continuum Set OmegaAD.Tree
variable {T : Ground} {M : Model T}

namespace Batch
variable {A : ℕ → M.Param} {p : M.pts}
    (F : Run (tests A) ∅ p.val ∅)

def generated (F : Run (tests A) ∅ p.val ∅) := {q : M.pts | ∃ i, F.r i ≤ q.val}

theorem generic : M.Generic p (generated F) := by
  refine ⟨⟨0,F.first.le⟩,?_,?_,?_⟩
  · rintro q ⟨i,k⟩ r e
    exact ⟨i,k.trans e⟩
  · rintro q ⟨i,k⟩ r ⟨j,l⟩
    exact ⟨⟨_,F.inside (max i j)⟩,⟨_,le_rfl⟩,(F.down (le_max_left ..)).trans k,
      (F.down (le_max_right ..)).trans l⟩
  · intro D m
    obtain ⟨i,k⟩ := F.meets D (Or.inl m)
    exact ⟨⟨_,F.inside i⟩,⟨_,le_rfl⟩,k⟩

theorem passes (n : ℕ) : M.localData.Pass (A n) (generated F) := by
  refine ⟨F.g ∘ embed A n,?_,?_⟩
  · rintro q ⟨i,k⟩ b
    have h := (bundle A).rises k (M.low _ (F.inside i)) (embed A n b)
    have z := h.trans_lt (F.above i _)
    change q.val.pay q.val.ht (atCut A q.val.ht (embed A n b)) < _ at z
    rw [below A (M.low _ q.property)] at z
    exact z
  · rintro t m ⟨i,k⟩
    have h : Fulfills (Word.map (embed A n) '' t.2) F.g :=
      F.honors i (item A n t) (mem_iUnion.mpr ⟨n,mem_image_of_mem _ m⟩) k
    exact fun s f => lift_req h s f

end Batch

theorem intersect (p : M.pts) (A : ℕ → M.Param) :
    ∃ G, ∀ n, G ∈ M.system p (A n) := by
  obtain ⟨F⟩ := run (Batch.tests A) p.property (E := ∅) countable_empty (by simp)
    (s := ∅) finite_empty (by simp [Room])
  exact ⟨Batch.generated F,fun n => ⟨Batch.generic F,Batch.passes F n⟩⟩

end OmegaAD.Spec.Model
