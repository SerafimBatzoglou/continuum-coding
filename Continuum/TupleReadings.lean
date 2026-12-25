import Continuum.TupleBound

/-! # Reading a short tuple of paths in the preceding order -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {R : Type} [Preorder R] {τ : Cardinal.{0}} {G : Ranked R P ρ}
    {a c d : R} {u : Set I}

theorem read_paths (s : G.Fuses τ) (sz : #J < ρ) (h : Index ρ) (X : J → Path R ρ) (a : R) :
    ∃ c ≤ a, ∃ Y : J → Path P ρ, ∀ j, Agree c h (X j) (project G.toProjection (Y j)) := by
  have small : #(J × Iio h) < ρ := by
    rw [mk_prod,lift_id,lift_id]
    exact mul_lt_of_lt s.reg.unct.le sz (Index.small h)
  obtain ⟨c,l,M,v⟩ := s.short small (fun t => X t.1 t.2.val) a
  let Y (j : J) (i : Index ρ) := if d : i < h then M (j,⟨i,d⟩) else ⊥
  refine ⟨c,l,Y,fun j i t => ?_⟩
  rw [project,show Y j i = _ from dite_eq_left t]
  exact v (j,⟨i,t⟩)

theorem bounded_nodes (bd : Bounded ρ R) (reg : RegularHeight ρ) (sz : #J < ρ)
    {X : J → Node θ ρ → Value R} (tot : ∀ j, (⨆ v, X j v).atCond a) :
    ∃ c ≤ a, ∃ h : Index ρ, ∀ j d, d ≤ c → ∃ e ≤ d, ∃ v, v.1 < h ∧ (X j v).atCond e := by
  obtain ⟨c,l,S,small,m⟩ := Bounded.dense bd sz (p := a)
    (F := fun j v d => (X j v).atCond d)
    (fun j => (some_at ..).mp (tot j)) (fun _ _ _ _ l => Value.down _ l)
  obtain ⟨h,g⟩ := reg.strict_bound small (fun v => v.val.1)
  refine ⟨c,l,h,fun j d k => ?_⟩
  obtain ⟨e,t,v,y,z⟩ := m j d k
  exact ⟨e,t,v,g ⟨v,y⟩,z⟩

def ExtendsTuple (L : I → Levels P θ ρ) (X : u → Node θ ρ → Value P)
    (h : Index ρ) (Y : u → Path P ρ) (p : P) :=
  ∀ b q, q ≤ p → ∃ r ≤ q, ∃ v, v.1 ≤ h ∧ (X b v).atCond r ∧
    Agree r v.1 (branchAt (L b.val) v) (Y b)

theorem ExtendsTuple.further {L : I → Levels P θ ρ} {X : u → Node θ ρ → Value P}
    {Y Z : u → Path P ρ} (g : ExtendsTuple L X i Y p) (l : q ≤ p) (t : i ≤ h)
    (v : ∀ b, Agree q i (Y b) (Z b)) : ExtendsTuple L X h Z q := by
  intro b r d
  obtain ⟨z,k,a,y,m,w⟩ := g b r (d.trans l)
  exact ⟨z,k,a,y.trans t,m,w.trans (((v b).down (k.trans d)).cut y)⟩



theorem pick_paths {L : I → Levels P θ ρ} {X : u → Node θ ρ → Value P}
    {M : u → Level P θ ρ}
    (e : ∀ b : u, ∀ i ≤ h, Equal p i (L b.val i) (M b))
    (tot : ∀ b q, q ≤ p → ∃ r ≤ q, ∃ v, v.1 ≤ h ∧ (X b v).atCond r) :
    ∃ Y, (∀ b, Through p h (M b) (Y b)) ∧ ExtendsTuple L X h Y p := by
  let F b k q := ∃ v, v.1 ≤ h ∧ (X b v).atCond q ∧
    Agree q v.1 (branchAt (L b.val) v) (M b k)
  have many (b : u) (q) (d : q ≤ p) : ∃ r ≤ q, ∃ k, F b k r := by
    obtain ⟨r,l,v,t,m⟩ := tot b q d
    have v' : Through r v.1 (M b) (branchAt (L b.val) v) :=
      (e b v.1 t r (l.trans d) _).mp (.entry _ _ _ _)
    obtain ⟨z,g,k,y⟩ := v' r le_rfl
    exact ⟨z,g.trans l,k,v,t,Value.down _ g m,y⟩
  obtain ⟨D,fn,w⟩ := select many (by
    rintro b k q r d ⟨v,t,m,y⟩
    exact ⟨v,t,Value.down _ d m,y.down d⟩)
  let Y b i := traceBit (D b) (fun k => M b k i)
  have read (b q) (l : q ≤ p) (k) (m : (D b k).atCond q) :
      Agree q h (Y b) (M b k) :=
    fun _ _ _ d => trace_at fn _ (d.trans l) (Value.down _ d m)
  refine ⟨Y,?_,?_⟩
  · intro b q d
    obtain ⟨z,l,k,m⟩ := (some_at ..).mp (fn.total b) q d
    exact ⟨z,l,k,read b z (l.trans d) k m⟩
  intro b q d
  obtain ⟨r,l,k,m⟩ := (some_at ..).mp (fn.total b) q d
  obtain ⟨z,g,v,t,n,y⟩ := w b k r m r le_rfl
  exact ⟨z,g.trans l,v,t,n,y.trans (((read b r (l.trans d) k m).down g).symm.cut t)⟩

end Continuum.Preparation.Batch.Grove
end
