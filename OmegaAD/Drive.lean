import OmegaAD.Driver

noncomputable section
namespace OmegaAD.Spec.Driver
open Set
variable {P X : Type} [Preorder P] {D : Driver P X} {p : P} {s : Caps X}

structure Completion (D : Driver P X) (p : P) (s : Caps X) where
  run : ℕ → P
  values : X → ℚ
  first : run 0 = p
  downward : Antitone run
  ready : ∀ n, D.ready n (run n)
  move : ∀ n, D.move n (run n) (run (n+1))
  bounded : ∀ x ∈ s, values x.1 < x.2
  above : ∀ n x, D.cost (run n) x < values x
  honors : ∀ n t, t ∈ D.jobs → t.1 (run n) → Fulfills t.2 values

namespace Path
variable (F : D.Path p s)

def run (n : ℕ) := (F.a n).point

theorem downward : Antitone F.run :=
  antitone_nat_of_succ_le fun n => (F.link n).down

theorem growing : Monotone (fun n => (F.a n).caps) :=
  monotone_nat_of_le_succ fun n => (F.link n).larger

theorem covers (x : X) : ∃ v, ∃ n, (x,v) ∈ (F.a n).caps := by
  obtain ⟨n,_,h⟩ := F.often (some (.inl x)) 0
  have t := (F.link n).done
  rw [h] at t
  obtain ⟨⟨_,v⟩,m,rfl⟩ := t
  exact ⟨v,n+1,m⟩

def value (x : X) := (F.covers x).choose

theorem agree {x : X} {z : ℚ} {n : ℕ} (m : (x,z) ∈ (F.a n).caps) : F.value x = z := by
  obtain ⟨k,t⟩ := (F.covers x).choose_spec
  exact (F.a (max k n)).legal.unique x _ _ (F.growing (le_max_left ..) t)
    (F.growing (le_max_right ..) m)

def finish (rises : ∀ n k, n ≤ k → ∀ x, D.cost (F.run n) x ≤ D.cost (F.run k) x) : Completion D p s where
  run := F.run
  values := F.value
  first := F.first
  downward := F.downward
  ready n := (F.a n).ready
  move n := (F.link n).action
  bounded := by
    intro x m
    obtain ⟨z,h,v⟩ := F.caps x m
    exact (F.agree v).trans_lt h
  above := by
    intro n x
    obtain ⟨k,t⟩ := (F.covers x).choose_spec
    have h := (F.a (max k n)).legal.room _ (F.growing (le_max_left ..) t)
    exact (rises n (max k n) (le_max_right ..) x).trans_lt h
  honors := by
    intro k t b e u fin
    obtain ⟨n,l,h⟩ := F.often (some (.inr (⟨t,b⟩,fin.toFinset))) k
    have z := (F.link n).done
    rw [h] at z
    obtain ⟨w,m,v,d⟩ := z (D.monotone _ b _ _ (F.downward l) e)
    refine ⟨w,m,fun i j => v i (fin.mem_toFinset.mpr j),?_⟩
    intro i
    obtain ⟨r,k',s'⟩ := d i
    exact (F.agree s').trans_lt k'
end Path

end OmegaAD.Spec.Driver
