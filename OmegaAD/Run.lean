import OmegaAD.Models

/-! Fusion with optional additional dense targets, and arbitrary
countably many tests activated by conditions of the run. -/
noncomputable section
namespace OmegaAD.Spec.Model
open Continuum OmegaAD.Tree Set
variable {T : Ground} {X : Type} {M : Model T} {B : Bundle T M.cut X}

structure Tests (M : Model T) (B : Bundle T M.cut X) where
  list : Set (Test (Cond T) X)
  few : list.Countable
  monotone : ∀ t ∈ list, ∀ p q, q ≤ p → t.1 p → t.1 q
  available : ∀ p ∈ M.pts, ∀ t ∈ list, t.1 p → ∀ s : Set X, s.Finite →
    ∃ w ∈ t.2, Function.Injective w.node ∧ w.Avoids s ∧ w.Above (B.cost p)

def Tests.union (A C : M.Tests B) : M.Tests B where
  list := A.list ∪ C.list
  few := A.few.union C.few
  monotone t m := m.elim (A.monotone t) (C.monotone t)
  available p u t m := m.elim (A.available p u t) (C.available p u t)

structure Run (J : M.Tests B) (E : Set (Set (Cond T))) (p : Cond T) (s : Caps X) where
  r : ℕ → Cond T
  g : X → ℚ
  first : r 0 = p
  down : Antitone r
  inside : ∀ n, r n ∈ M.pts
  meets : ∀ D ∈ M.sets ∪ E, ∃ n, r n ∈ D
  bounded : Room g s
  above : ∀ n x, B.cost (r n) x < g x
  honors : ∀ n t, t ∈ J.list → t.1 (r n) → Fulfills t.2 g

variable {J : M.Tests B} {E : Set (Set (Cond T))} {p : Cond T} {s : Caps X}

theorem Run.high (F : Run J E p s) (a) (l : a < M.cut) : ∃ n, a ≤ (F.r n).ht :=
  F.meets _ (Or.inl (M.height _ l))

theorem Run.master (F : Run J E p s) {q} (h : ∀ n, q ≤ F.r n) : M.Master q := by
  intro D m
  obtain ⟨n,e⟩ := F.meets _ (Or.inl m)
  exact ⟨_,F.inside n,e,h n⟩

theorem run [Countable X] [Nonempty X] (J : M.Tests B) (m : p ∈ M.pts) (few : E.Countable)
    (extra : ∀ D ∈ E, M.Works B D) (f : Set.Finite s) (b : Room (B.cost p) s) :
    Nonempty (Run J E p s) := by
  let S := M.sets ∪ E
  let _ : Countable S := (M.few.union few).to_subtype
  let _ : Nonempty S := ⟨⟨_,Or.inl (M.height _ M.limit.1)⟩⟩
  obtain ⟨a,z⟩ := exists_surjective_nat S
  have ok (n) : M.Works B (a n).val := (a n).property.elim (M.works B) (extra _)
  let D : Driver (Cond T) X :=
    { ready := fun _ q => q ∈ M.pts
      move := fun n _ q => q ∈ (a n).val
      cost := B.cost
      jobs := J.list
      few := J.few
      monotone := J.monotone
      available := fun _ => J.available
      advance := by
        intro n q u t d
        obtain ⟨v,e,k,l,w⟩ := ok n q u t d
        exact ⟨v,k,e,l,w⟩ }
  let F := D.generate m f b
  let A := F.finish (fun _ k l => B.rises (F.downward l) (M.low _ (F.a k).ready))
  refine ⟨A.run,A.values,A.first,A.downward,A.ready,?_,A.bounded,A.above,A.honors⟩
  intro C h
  obtain ⟨i,u⟩ := z ⟨C,h⟩
  have w : A.run (i+1) ∈ (a i).val := A.move i
  exact ⟨_,by rwa [u] at w⟩

def top (M : Model T) := actual T M.limit

def own (M : Model T) : M.Tests M.top where
  list := jobs M.library M.cut
  few := jobs_small _ M.small_library _
  monotone _ u _ _ e := jobs_mono u e
  available p h _ m := Spec.available m (M.low p h).le

end OmegaAD.Spec.Model
