import OmegaAD.Local

/-! Actual top requirements, transported to paths in the collapse.
All the uncollapsed data occur in the choice of parameter alone. -/
noncomputable section
namespace OmegaAD.Spec.Model
open Continuum Set OmegaAD.Tree
variable {T : Ground} (M : Model T)

def topPath : ℕ ↪ ↥(range M.trail) :=
  ⟨fun i => ⟨_,mem_range_self i⟩,
    fun _ _ k => M.trail_inj (congrArg (fun z : range M.trail => z.val) k)⟩

def request (p : M.pts) (H : Req ℕ) :=
  (p,Word.map M.topPath '' H)

def parameter : M.Param where
  branches := range M.trail
  small := countable_range _
  legal := by
    rintro _ ⟨i,rfl⟩
    exact M.trail_legal i
  asks := ⋃ p : M.pts, ⋃ Γ ∈ p.val.book, M.request p '' Γ.family M.cut
  few := by
    let _ := M.small.to_subtype
    exact countable_iUnion fun p => p.val.count.biUnion (fun Γ _ => (Γ.small _).image _)
  distinct := by
    intro t m
    obtain ⟨p,r⟩ := mem_iUnion.mp m
    obtain ⟨Γ,_,H,k,rfl⟩ := mem_iUnion₂.mp r
    rintro _ ⟨w,l,rfl⟩
    exact M.topPath.injective.comp (Γ.shape _ _ k w l).2.2
  projects := by
    intro t m
    obtain ⟨p,r⟩ := mem_iUnion.mp m
    obtain ⟨Γ,g,H,k,rfl⟩ := mem_iUnion₂.mp r
    intro q l
    have j : Γ ∈ q.val.book := (show q.val ≤ p.val from l).sub g
    have w := Γ.down k (q.val.early _ j) (M.low _ q.property).le
    unfold request
    dsimp only
    rw [image_image]
    exact q.val.honors Γ j _ w

variable {M} {p : M.pts} {G : Set M.pts}

theorem bound_all (h : M.Generic p G) (u : M.localData.Pass M.parameter G) :
    ∃ q : Cond T, ∀ r ∈ G, q ≤ r.val := by
  obtain ⟨g,a,f⟩ := u
  let S := Subtype.val '' G
  let B := ⋃ r ∈ S, r.book
  have few : B.Countable := M.small_library.mono (by
    intro Γ m
    obtain ⟨_,⟨r,_,rfl⟩,k⟩ := mem_iUnion₂.mp m
    exact mem_iUnion₂.mpr ⟨_,r.property,k⟩)
  have early : ∀ Γ ∈ B, Γ.start ≤ M.cut := by
    intro Γ m
    obtain ⟨_,⟨r,_,rfl⟩,k⟩ := mem_iUnion₂.mp m
    exact (r.val.early _ k).trans (M.low _ r.property).le
  have ok : completeAt T M.cut B (g ∘ M.topPath) := by
    intro Γ m H k
    obtain ⟨_,⟨r,y,rfl⟩,j⟩ := mem_iUnion₂.mp m
    have d : Fulfills (Word.map M.topPath '' H) g :=
      f (M.request r H) (mem_iUnion.mpr ⟨r,mem_iUnion₂.mpr ⟨Γ,j,H,k,rfl⟩⟩) y
    exact fun s l => lift_req d s l
  have c : Coherent S M.cut (g ∘ M.topPath) := by
    constructor
    · rintro _ ⟨q,m,rfl⟩ _ ⟨r,n,rfl⟩
      obtain ⟨z,v,l,k⟩ := h.directed _ m _ n
      exact ⟨_,mem_image_of_mem _ v,l,k⟩
    · rintro _ ⟨q,_,rfl⟩
      exact M.low _ q.property
    · intro i l
      obtain ⟨q,m,k⟩ := h.meets _ (M.height i l)
      exact ⟨_,mem_image_of_mem _ m,k⟩
    · rintro _ ⟨q,m,rfl⟩ x
      exact a q m (M.topPath x)
  exact ⟨c.join B few early ok,fun r m => c.join_le (mem_image_of_mem _ m)
    (fun _ j => mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ m,j⟩)⟩

end OmegaAD.Spec.Model
