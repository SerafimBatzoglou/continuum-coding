import OmegaAD.Single

/-! Towers are indexed on a closed interval of countable ordinals.
Reflection of a witness from the previous segment is existential.
No choice function or master existence is assumed. -/
noncomputable section
namespace OmegaAD.Spec
open Continuum Set OmegaAD.Tree
variable {T : Ground} {i j k a : I} {p q : Cond T}

abbrev Tower (T : Ground) := I → Model T

namespace Tower
variable (M : Tower T)

def Through (i j : I) (q : Cond T) :=
  ∀ k, i ≤ k → k ≤ j → (M k).Master q

def Target (i j : I) (p : Cond T) (s : Caps ℕ) (q : Cond T) :=
  q ≤ p ∧ q.ht = (M j).cut ∧ Through M i j q ∧ Room (q.value (M j).cut) s

structure Chain (M : Tower T) (a : I) : Prop where
  cuts : ∀ i j, i < j → j ≤ a → (M i).cut < (M j).cut
  nested : ∀ i j, i ≤ j → j ≤ a → (M i).pts ⊆ (M j).pts
  cont : ∀ j ≤ a, j ∈ limits → ∀ i < j, ∀ D ∈ (M j).sets, ∃ k ≥ i, k < j ∧ D ∈ (M k).sets
  reflect : ∀ i j, i ≤ j → j < a → ∀ p ∈ (M i).pts, ∀ s : Caps ℕ, s.Finite →
    (∃ q, Target M i j p s q) → ∃ q ∈ (M (inc j)).pts, Target M i j p s q

def Result (a : I) := ∀ i ≤ a, ∀ p ∈ (M i).pts, ∀ s : Caps ℕ,
  s.Finite → Room (p.value (M a).cut) s → ∃ q, Target M i a p s q

variable {M}
theorem step (h : Chain M a) (res : Result M j) (l : i ≤ j) (k : j < a)
    (m : p ∈ (M i).pts) {s} (f : Set.Finite s) (b : Room (p.value (M a).cut) s) :
    ∃ q ∈ (M (inc j)).pts, q ≤ p ∧ q.ht = (M j).cut ∧ Through M i j q ∧
      Room (q.value (M a).cut) s := by
  let B := (M a).top
  have e := h.cuts _ _ k le_rfl
  have u := (M j).low _ (h.nested _ _ l k.le m)
  have v := res i l p m (B.project (M j).cut s) (f.image _) ((B.room u.le e).mpr b)
  have x : ∃ q ∈ (M (inc j)).pts, Target M i j p (B.project (M j).cut s) q :=
    h.reflect i j l k p m (B.project (M j).cut s) (f.image _) v
  obtain ⟨q,y,g,z,w,t⟩ := x
  exact ⟨q,y,g,z,w,(B.room z.le e).mp t⟩

theorem last (h : Chain M a) (ih : ∀ j < a, Result M j) (l : i < a)
    (k : j < a) (z : inc j = a) (m : p ∈ (M i).pts) {s} (f : Set.Finite s)
    (b : Room (p.value (M a).cut) s) : ∃ q, Target M i a p s q := by
  have d := Pattern.below_inc.mp (l.trans_eq z.symm)
  obtain ⟨r,e,g,_,w,t⟩ := step h (ih _ k) d k m f b
  rw [z] at e
  obtain ⟨q,n,y,u,v⟩ := (M a).proper e f t
  refine ⟨q,n.trans g,y,?_,v⟩
  intro c x ca
  rcases ca.eq_or_lt with rfl|c'
  · exact u
  exact (M c).master_mono (w _ x (Pattern.below_inc.mp (c'.trans_eq z.symm))) n

structure Ladder (i a : I) where
  f : ℕ → I
  low : ∀ n, f n < a
  start : i ≤ f 0
  up : ∀ n, f n < f (n+1)
  high : ∀ j < a, ∃ n, j ≤ f n

theorem ladder (l : i < a) (y : a ∈ limits) : Nonempty (Ladder i a) := by
  let _ : Countable (Iio a) := mu_initial a
  let _ : Nonempty (Iio a) := ⟨⟨i,l⟩⟩
  obtain ⟨g,t⟩ := exists_surjective_nat (Iio a)
  let f : ℕ → I := Nat.rec i (fun n b => max (inc b) (g n).val)
  refine ⟨f,?_,le_rfl,fun n => (inc_higher _).trans_le (le_max_left ..),?_⟩
  · intro n
    induction n with
    | zero => exact l
    | succ n ih => exact max_lt (y.2 _ ih) (g n).property
  · intro j u
    obtain ⟨n,m⟩ := t ⟨j,u⟩
    exact ⟨n+1,(congrArg Subtype.val m).symm.trans_le (le_max_right ..)⟩

end Tower
end OmegaAD.Spec
