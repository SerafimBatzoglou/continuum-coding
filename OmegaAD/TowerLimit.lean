import OmegaAD.Tower

/-! At the limit, a run of masters for successive intervals. It
suffices to extend a witness in each dense set, as ordinary dense
sets were not required to be open. -/
noncomputable section
namespace OmegaAD.Spec.Tower
open Continuum Set OmegaAD.Tree OmegaAD.Spec.Model
variable {T : Ground} {i j a : I} {p : Cond T} {M : Tower T}

namespace Ladder
variable (L : Ladder i a)
def left : ℕ → I
| 0 => i
| n+1 => inc (L.f n)

theorem le (n : ℕ) : L.left n ≤ L.f n := by
  cases n with
  | zero => exact L.start
  | succ n => exact inc_le.mpr (L.up n)

theorem lower (n : ℕ) : L.left n < a := (L.le n).trans_lt (L.low n)

theorem covers (u : i ≤ j) (l : j < a) : ∃ n, L.left n ≤ j ∧ j ≤ L.f n := by
  have step (n) (b : j ≤ L.f n) : ∃ m, L.left m ≤ j ∧ j ≤ L.f m := by
    induction n with
    | zero => exact ⟨0,u,b⟩
    | succ n ih =>
      rcases le_or_gt j (L.f n) with h|h
      · exact ih h
      exact ⟨n+1,inc_le.mpr h,b⟩
  obtain ⟨n,h⟩ := L.high _ l
  exact step n h

def build (h : Chain M a) (ih : ∀ j < a, Result M j) : Driver (Cond T) ℕ where
  ready n q := q ∈ (M (L.left n)).pts
  move n _ r := Through M (L.left n) (L.f n) r
  cost := (M a).top.cost
  jobs := (M a).own.list
  few := (M a).own.few
  monotone := (M a).own.monotone
  available n q m := (M a).own.available q (h.nested _ _ (L.lower n).le le_rfl m)
  advance := by
    intro n q m s k
    obtain ⟨r,g,e,_,w,t⟩ := step h (ih _ (L.low n)) (L.le n) (L.low n) m k.finite k.room
    exact ⟨r,e,g,w,t⟩

include L in
theorem limit (h : Chain M a) (ih : ∀ j < a, Result M j) (l : i < a)
    (y : a ∈ limits) (m : p ∈ (M i).pts) {s} (f : Set.Finite s)
    (b : Room (p.value (M a).cut) s) : ∃ q, Target M i a p s q := by
  let D := L.build h ih
  let P := D.generate (p := p) (s := s) m f b
  have inside (n) : P.run n ∈ (M a).pts := h.nested _ _ (L.lower n).le le_rfl (P.a n).ready
  let F := P.finish (fun _ k e => (M a).top.rises (P.downward e) ((M a).low _ (inside k)))
  have prior (k) (u : i ≤ k) (v : k < a) : ∃ n, (M k).Master (F.run n) := by
    obtain ⟨n,g,w⟩ := L.covers u v
    exact ⟨n+1,F.move n k g w⟩
  have meet (C) (d : C ∈ (M a).sets) :
      ∃ n, ∃ r ∈ (M a).pts, r ∈ C ∧ F.run n ≤ r := by
    obtain ⟨k,x,v,g⟩ := h.cont a le_rfl y i l C d
    obtain ⟨n,u⟩ := prior k x v
    obtain ⟨r,t,z,e⟩ := u _ g
    exact ⟨n,r,h.nested _ _ v.le le_rfl t,z,e⟩
  have high (c) (v : c < (M a).cut) : ∃ n, c ≤ (F.run n).ht := by
    obtain ⟨n,r,_,u,e⟩ := meet _ ((M a).height c v)
    exact ⟨n,(show c ≤ r.ht from u).trans e.ht⟩
  have low (n) : (F.run n).ht < (M a).cut := (M a).low _ (inside n)
  have A : Coherent (range F.run) (M a).cut F.values :=
    chain_good F.downward low high F.above
  have ok : completeAt T (M a).cut (books F.run) F.values := by
    intro Γ u H j
    obtain ⟨n,w⟩ := mem_iUnion.mp u
    have t : Γ ∈ (M a).library := mem_iUnion₂.mpr ⟨_,inside n,w⟩
    exact F.honors n ((fun q => Γ ∈ q.book),H) (mem_iUnion₂.mpr ⟨Γ,t,H,j,rfl⟩) w
  let q := A.join (books F.run) (books_small _) (books_early low) ok
  have ext (n) : q ≤ F.run n := A.join_le (mem_range_self n)
    (subset_iUnion (fun k => (F.run k).book) n)
  refine ⟨q,(ext 0).trans_eq F.first,rfl,?_,?_⟩
  · intro k x v
    rcases v.eq_or_lt with rfl|v
    · intro C d
      obtain ⟨n,r,t,z,e⟩ := meet C d
      exact ⟨r,t,z,(ext n).trans e⟩
    obtain ⟨n,u⟩ := prior k x v
    exact (M k).master_mono u (ext n)
  · intro t u
    exact ((q.at_top t.1).trans (congrFun A.top t.1)).trans_lt (F.bounded t u)

end Ladder

theorem result (h : Chain M a) : Result M a := by
  induction a using (wellFounded_lt (α := I)).induction with
  | h a rec =>
    have ih (j) (l : j < a) : Result M j :=
      rec j l ⟨fun i k d e => h.cuts i k d (e.trans l.le),
        fun i k d e => h.nested i k d (e.trans l.le),
        fun i e => h.cont i (e.trans l.le),
        fun i k d e => h.reflect i k d (e.trans l)⟩
    intro i l p m s f b
    rcases l.eq_or_lt with rfl|l
    · obtain ⟨q,g,z,u,v⟩ := (M i).proper m f b
      exact ⟨q,g,z,fun k x y => le_antisymm x y ▸ u,v⟩
    by_cases y : a ∈ limits
    · obtain ⟨L⟩ := ladder l y
      exact L.limit h ih l y m f b
    have ex : ¬∀ j < a, inc j < a := fun u => y ⟨(Pattern.zero_le _).trans_lt l,u⟩
    push Not at ex
    obtain ⟨j,k,e⟩ := ex
    exact last h ih l k (le_antisymm (inc_le.mpr k) e) m f b

end OmegaAD.Spec.Tower
