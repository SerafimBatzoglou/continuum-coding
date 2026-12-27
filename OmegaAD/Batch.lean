import OmegaAD.Local

noncomputable section
namespace OmegaAD.Spec.Model
open Continuum Set OmegaAD.Tree
variable {T : Ground} {M : Model T}

namespace Batch
variable (A : ℕ → M.Param)

def paths : Set (PathAt M.cut) := insert (M.trail 0) (⋃ n, (A n).branches)
abbrev X := ↥(paths A)
instance : Countable (X A) :=
  ((countable_iUnion (fun n => (A n).small)).insert _).to_subtype
instance : Nonempty (X A) := ⟨⟨_,Or.inl rfl⟩⟩

theorem branch (x : X A) : M.localData.Branch x.val := by
  rcases x.property with m|m
  · rw [show x.val = M.trail 0 from m]
    exact M.trail_legal _
  obtain ⟨n,h⟩ := mem_iUnion.mp m
  exact (A n).legal _ h

open Classical in
def atCut (a : I) (x : X A) : ℕ := if h : a < M.cut then x.val ⟨a,h⟩ else 0

theorem below {a} (h : a < M.cut) (x) : atCut A a x = x.val ⟨a,h⟩ := by
  rw [atCut,dite_eq_left h]

def bundle : Bundle T M.cut (X A) where
  limit := M.limit
  proj := atCut A
  legal a h x := by rw [below A h]; exact (branch A x).1 ⟨a,h⟩
  follows := by
    intro a b k l x
    rw [below A l,below A (k.trans_lt l)]
    rcases k.eq_or_lt with rfl|k
    · exact T.anc_self ..
    exact T.anc_of ((branch A x).2 ⟨a,k.trans l⟩ ⟨b,l⟩ k)
  diff := by
    intro x y k
    by_contra! e
    apply k
    apply Subtype.ext
    funext a
    exact (below A a.property x).symm.trans ((e _ a.property).trans (below A a.property y))

def embed (n : ℕ) : (A n).branches ↪ X A :=
  ⟨fun x => ⟨x.val,Or.inr (mem_iUnion.mpr ⟨n,x.property⟩)⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : X A => z.val) h)⟩

def item (n : ℕ) (t : M.pts × Req (A n).branches) : Test (Cond T) (X A) :=
  (fun p => p ≤ t.1.val,Word.map (embed A n) '' t.2)

def tests : M.Tests (bundle A) where
  list := ⋃ n, item A n '' (A n).asks
  few := countable_iUnion fun n => (A n).few.image _
  monotone := by
    intro t m p q k
    obtain ⟨n,r,u,rfl⟩ := mem_iUnion.mp m
    exact fun l => k.trans l
  available := by
    intro p m t u l s f
    obtain ⟨n,r,v,rfl⟩ := mem_iUnion.mp u
    let z : M.pts := ⟨p,m⟩
    let g := (bundle A).proj p.ht
    have eq (b : (A n).branches) :
        M.localData.atLevel z b.val = g (embed A n b) := (below A (M.low p m) (embed A n b)).symm
    have h := (A n).projects r v z l
    obtain ⟨w,i,j,k⟩ := h _ (f.image g)
    obtain ⟨y,a,rfl⟩ := i
    refine ⟨_,mem_image_of_mem _ a,(embed A n).injective.comp ((A n).distinct _ v _ a),?_,?_⟩
    · intro i m'
      apply j i
      exact ⟨_,m',(eq _).symm⟩
    · intro i
      have d : p.pay p.ht (M.localData.atLevel z (y.node i).val) < y.price i := k i
      rw [eq] at d
      exact d

end Batch
end OmegaAD.Spec.Model
