import OmegaAD.Single

/-! Data used from a countable model isomorphism. No requirement
that the promise sets be fixed. -/
noncomputable section
namespace OmegaAD.Spec.Model
open Continuum Set OmegaAD.Tree
variable {T : Ground} {M N : Model T}

structure Twins (M N : Model T) where
  map : Cond T → Cond T
  inside : ∀ p ∈ M.pts, map p ∈ N.pts
  order : ∀ p ∈ M.pts, ∀ q ∈ M.pts, p ≤ q → map p ≤ map q
  incompat : ∀ p ∈ M.pts, ∀ q ∈ M.pts, ¬Compatible p q → ¬Compatible (map p) (map q)
  height : ∀ p ∈ M.pts, (map p).ht = p.ht
  pay : ∀ p ∈ M.pts, (map p).pay = p.pay
  dense : ∀ E ∈ N.sets, ∃ D ∈ M.sets, ∀ p ∈ M.pts, p ∈ D → map p ∈ E

namespace Twins
variable (h : Twins M N)

def guard (h : Twins M N) (Γ : Promise T) (p : Cond T) :=
  ∃ q ∈ M.pts, p ≤ q ∧ Γ ∈ (h.map q).book

theorem active {p : Cond T} (m : p ∈ M.pts) {Γ} (u : h.guard Γ p) :
    Γ ∈ (h.map p).book := by
  obtain ⟨q,n,e,j⟩ := u
  exact (h.order p m q n e).sub j

def copied (h : Twins M N) : M.Tests M.top where
  list := ⋃ Γ ∈ N.library, (fun H => (h.guard Γ,H)) '' Γ.family M.cut
  few := N.small_library.biUnion fun Γ _ => (Γ.small _).image _
  monotone := by
    intro t m p q l
    obtain ⟨Γ,_,_,_,rfl⟩ := mem_iUnion₂.mp m
    rintro ⟨r,n,e,j⟩
    exact ⟨r,n,l.trans e,j⟩
  available := by
    intro p m t y u s f
    obtain ⟨Γ,_,H,j,rfl⟩ := mem_iUnion₂.mp y
    have z := h.height _ m
    have k := (z.trans_lt (M.low p m)).le
    obtain ⟨w,b,a,d⟩ := (h.map p).lift k (h.active m u) j s f
    refine ⟨w,b,(Γ.shape _ _ j w b).2.2,a,?_⟩
    have e := d.2.2
    unfold Cond.value at e
    rw [z,h.pay p m] at e
    exact e

def paired (h : Twins M N) := M.own.union h.copied
variable {p : Cond T} (F : Run h.paired ∅ p ∅)

theorem complete (F : Run h.paired ∅ p ∅) :
    completeAt T M.cut (books (h.map ∘ F.r)) F.g := by
  intro Γ m H j
  obtain ⟨n,k⟩ := mem_iUnion.mp m
  have y : Γ ∈ N.library := mem_iUnion₂.mpr ⟨_,h.inside _ (F.inside n),k⟩
  exact F.honors n (h.guard Γ,H) (Or.inr (mem_iUnion₂.mpr ⟨Γ,y,H,j,rfl⟩))
    ⟨_,F.inside n,le_rfl,k⟩

theorem pair (F : Run h.paired ∅ p ∅) :
    ∃ q : Cond T, ∀ n, q ≤ F.r n ∧ q ≤ h.map (F.r n) := by
  let A := F.coherent
  let V := books F.r ∪ books (h.map ∘ F.r)
  have few : V.Countable := (books_small _).union (books_small _)
  have early : ∀ Γ ∈ V, Γ.start ≤ M.cut := by
    intro Γ g
    exact g.elim (books_early F.low _)
      (books_early (r := h.map ∘ F.r) (fun i => (h.height _ (F.inside i)).trans_lt (F.low i)) _)
  have ok : completeAt T M.cut V F.g := by
    intro Γ g
    exact g.elim (F.complete subset_union_left _) (h.complete F _)
  let q := A.join V few early ok
  refine ⟨q,fun n => ?_⟩
  have y : q ≤ F.r n := A.join_le (mem_range_self n)
    ((subset_iUnion (fun k => (F.r k).book) n).trans subset_union_left)
  refine ⟨y,Cond.Ext.mk ((h.height _ (F.inside n)).trans_le y.ht) ?_ ?_⟩
  · intro a l
    rw [h.pay _ (F.inside n)]
    exact y.same _ (l.trans_eq (h.height _ (F.inside n)))
  · exact fun _ m => Or.inr (mem_iUnion.mpr ⟨n,m⟩)

end Twins
end OmegaAD.Spec.Model
