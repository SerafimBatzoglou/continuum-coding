import OmegaAD.Run

/-! The single-model master has precisely the cut height, can meet
auxiliary tasks, and retains arbitrary finite strict ceilings. -/
noncomputable section
namespace OmegaAD.Spec.Model
open Continuum OmegaAD.Tree Set
variable {T : Ground} {M : Model T} {p : Cond T} {s : Caps ℕ}
    {E : Set (Set (Cond T))} {J : M.Tests M.top}

def books (r : ℕ → Cond T) := ⋃ n, (r n).book

theorem books_small (r : ℕ → Cond T) : (books r).Countable :=
  countable_iUnion fun n => (r n).count

theorem books_early {r : ℕ → Cond T} {δ} (low : ∀ i, (r i).ht < δ) :
    ∀ Γ ∈ books r, Γ.start ≤ δ := by
  intro Γ m
  obtain ⟨i,k⟩ := mem_iUnion.mp m
  exact ((r i).early Γ k).trans (low i).le

namespace Run
variable (F : Run J E p s)

theorem low (n : ℕ) : (F.r n).ht < M.cut := M.low _ (F.inside n)
theorem coherent : Coherent (range F.r) M.cut F.g :=
  chain_good F.down F.low F.high F.above

theorem complete (own : M.own.list ⊆ J.list) : completeAt T M.cut (books F.r) F.g := by
  intro Γ m H j
  obtain ⟨n,h⟩ := mem_iUnion.mp m
  have u : Γ ∈ M.library := mem_iUnion₂.mpr ⟨_,F.inside n,h⟩
  exact F.honors n ((fun q => Γ ∈ q.book),H)
    (own (mem_iUnion₂.mpr ⟨Γ,u,H,j,rfl⟩)) h

theorem bound (own : M.own.list ⊆ J.list) :
    ∃ q : Cond T, q.ht = M.cut ∧ (∀ n, q ≤ F.r n) ∧ Room (q.value M.cut) s := by
  let A := F.coherent
  let q := A.join (books F.r) (books_small _) (books_early F.low) (F.complete own)
  refine ⟨q,rfl,fun n => A.join_le (mem_range_self n) (subset_iUnion (fun k => (F.r k).book) n),?_⟩
  have e : q.value M.cut = F.g := by
    funext x
    rw [show M.cut = q.ht from rfl,Cond.at_top]
    exact congrFun A.top x
  rw [e]
  exact F.bounded

end Run

theorem single (M : Model T) (m : p ∈ M.pts)
    (f : s.Finite) (b : Room (p.value M.cut) s)
    (few : E.Countable) (extra : ∀ D ∈ E, M.Works M.top D) :
    ∃ q ≤ p, q.ht = M.cut ∧ M.Master q ∧ Room (q.value M.cut) s ∧
      ∀ D ∈ E, ∃ r ∈ M.pts, r ∈ D ∧ q ≤ r := by
  obtain ⟨F⟩ := run M.own m few extra f b
  obtain ⟨q,z,l,w⟩ := F.bound subset_rfl
  refine ⟨q,(l 0).trans_eq F.first,z,F.master l,w,?_⟩
  intro D h
  obtain ⟨i,g⟩ := F.meets D (Or.inr h)
  exact ⟨_,F.inside i,g,l i⟩

theorem proper (M : Model T) (m : p ∈ M.pts) (f : s.Finite) (b : Room (p.value M.cut) s) :
    ∃ q ≤ p, q.ht = M.cut ∧ M.Master q ∧ Room (q.value M.cut) s := by
  obtain ⟨q,l,z,h,y,_⟩ := M.single m f b countable_empty (by simp)
  exact ⟨q,l,z,h,y⟩

end OmegaAD.Spec.Model
