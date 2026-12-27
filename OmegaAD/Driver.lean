import OmegaAD.Commit

/-! Common finite-ceiling construction for a new level, a dense-set
sequence, towers and simultaneous tests. The active requirements are
countable in the outside construction and may enter late. -/
noncomputable section
namespace OmegaAD.Spec
open Set
variable {P X : Type} [Preorder P]

abbrev Test (P X : Type) := (P → Prop) × Req X

structure Driver (P X : Type) [Preorder P] where
  ready : ℕ → P → Prop
  move : ℕ → P → P → Prop
  cost : P → X → ℚ
  jobs : Set (Test P X)
  few : jobs.Countable
  monotone : ∀ t ∈ jobs, ∀ p q, q ≤ p → t.1 p → t.1 q
  available : ∀ n p, ready n p → ∀ t ∈ jobs, t.1 p →
    ∀ s : Set X, s.Finite →
      ∃ w ∈ t.2, Function.Injective w.node ∧ w.Avoids s ∧ w.Above (cost p)
  advance : ∀ n p, ready n p → ∀ s, Legal (cost p) s →
    ∃ q ≤ p, ready (n+1) q ∧ move n p q ∧ Room (cost q) s

namespace Driver
variable (D : Driver P X)
abbrev Task := Option (X ⊕ (D.jobs × Finset X))

def Done (z : D.Task) (p : P) (s : Caps X) : Prop :=
  match z with
  | none => True
  | some (.inl x) => x ∈ domain s
  | some (.inr (j,f)) => j.val.1 p → ∃ w ∈ j.val.2, w.Avoids f ∧ Holds s w

structure State (n : ℕ) where
  point : P
  caps : Caps X
  ready : D.ready n point
  legal : Legal (D.cost point) caps

structure Link {n : ℕ} (z : D.Task) (a : D.State n) (b : D.State (n+1)) : Prop where
  down : b.point ≤ a.point
  larger : a.caps ⊆ b.caps
  done : D.Done z a.point b.caps
  action : D.move n a.point b.point

theorem step {n : ℕ} (z : D.Task) (a : D.State n) :
    ∃ b : D.State (n+1), D.Link z a b := by
  have ex : ∃ t, a.caps ⊆ t ∧ Legal (D.cost a.point) t ∧ D.Done z a.point t := by
    rcases z with _|x
    · exact ⟨a.caps,subset_rfl,a.legal,trivial⟩
    rcases x with x|⟨j,f⟩
    · exact a.legal.node x
    by_cases h : j.val.1 a.point
    · obtain ⟨w,m,u,v,l⟩ := D.available _ _ a.ready _ j.property h
        (domain a.caps ∪ (f : Set X)) ((a.legal.finite.image _).union f.finite_toSet)
      obtain ⟨t,s,k,e⟩ := a.legal.word u (fun i b => v i (.inl b)) l
      exact ⟨t,s,k,fun _ => ⟨w,m,fun i b => v i (.inr b),e⟩⟩
    · exact ⟨a.caps,subset_rfl,a.legal,fun t => (h t).elim⟩
  obtain ⟨t,s,k,e⟩ := ex
  obtain ⟨q,l,r,g,h⟩ := D.advance n _ a.ready t k
  exact ⟨⟨q,t,r,k.finite,k.unique,h⟩,l,s,e,g⟩

theorem often [Countable X] : ∃ z : ℕ → D.Task, ∀ x k, ∃ n ≥ k, z n = x := by
  let _ := D.few.to_subtype
  obtain ⟨g,u⟩ := exists_surjective_nat D.Task
  refine ⟨fun n => g (Nat.unpair n).1,?_⟩
  intro x k
  obtain ⟨m,rfl⟩ := u x
  exact ⟨Nat.pair m k,Nat.right_le_pair _ _,by simp⟩

structure Path (p : P) (s : Caps X) where
  z : ℕ → D.Task
  often : ∀ x k, ∃ n ≥ k, z n = x
  a : ∀ n, D.State n
  first : (a 0).point = p
  caps : ∀ x ∈ s, ∃ r < x.2, (x.1,r) ∈ (a 0).caps
  link : ∀ n, D.Link (z n) (a n) (a (n+1))

def generate [Countable X] {p : P} {s : Caps X} (ok : D.ready 0 p)
    (fin : s.Finite) (b : Room (D.cost p) s) : D.Path p s := by
  let z := D.often.choose
  have hz := D.often.choose_spec
  let t := (initial _ _ fin b).choose
  have l := (initial _ _ fin b).choose_spec.1
  have m := (initial _ _ fin b).choose_spec.2
  let init : D.State 0 := ⟨p,t,ok,l⟩
  let a : ∀ n, D.State n := Nat.rec init (fun n u => (D.step (z n) u).choose)
  exact ⟨z,hz,a,rfl,m,fun n => (D.step (z n) (a n)).choose_spec⟩

end Driver
end OmegaAD.Spec
