import Continuum.GroveFusion

/-! # Lifting enumerated tree levels and reflecting the readings of old paths -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

variable {B : Levels P θ ρ} {R : Index ρ → P → Prop}

variable {R' : Type} [Preorder R'] {π : Projection R' P} {a c : R'}

def project (π : Projection R' P) (x : Path P ρ) : Path R' ρ :=
  fun i => pull π (x i)

def projectLevel (π : Projection R' P) (T : Level P θ ρ) : Level R' θ ρ :=
  fun a => project π (T a)

theorem agree_iff :
    Agree a i (project π x) (project π y) ↔ Agree (π.proj a) i x y :=
  ⟨fun m j l => Batch.reflect π (m j l),fun m j l _ d => m j l _ (π.mono d)⟩

theorem through_iff :
    Through a i (projectLevel π T) (project π x) ↔ Through (π.proj a) i T x := by
  constructor
  · intro m q d
    obtain ⟨c,l,k⟩ := π.lift a q d
    obtain ⟨z,w,b,e⟩ := m c l
    exact ⟨π.proj z,(π.mono w).trans k,b,agree_iff.mp e⟩
  intro m c l
  obtain ⟨r,k,b,e⟩ := m _ (π.mono l)
  obtain ⟨z,w,d⟩ := π.lift _ _ k
  exact ⟨z,w,b,agree_iff.mpr (e.down d)⟩

theorem Equal.lift (π : Projection R' P) (e : Equal (π.proj a) i T U) :
    Equal a i (projectLevel π T) (projectLevel π U) := by
  apply Equal.of_entries
  · exact fun b => through_iff.mpr ((e _ le_rfl _).mpr (.entry _ _ U b))
  exact fun b => through_iff.mpr ((e _ le_rfl _).mp (.entry _ _ T b))

variable {G : Ranked R' P ρ} {τ : Cardinal.{0}}

theorem old_prefix (s : G.Fuses τ) (i : Index ρ) (x : Path R' ρ) (a : R') :
    ∃ c ≤ a, ∃ y, Agree c i x (project G.toProjection y) := by
  obtain ⟨c,l,B,h⟩ := s.short (Index.small i) (fun j => x j.val) a
  let y (j : Index ρ) := if k : j < i then B ⟨j,k⟩ else ⊥
  refine ⟨c,l,y,fun j t => ?_⟩
  rw [project,show y j = _ from dite_eq_left t]
  exact h ⟨j,t⟩

theorem Good.lift (s : G.Fuses τ) (g : Good (G.proj a) h T) :
    Good a h (projectLevel G.toProjection T) := by
  intro i d sh c k x m
  apply Through.dense
  intro z l
  obtain ⟨w,e,y,v⟩ := old_prefix s i x z
  have wc := e.trans l
  have f : Through (G.proj w) i T y :=
    g i d sh _ (G.mono (wc.trans k)) y (fun j t =>
      through_iff.mp (((m j t).down wc).change (v.cut t.le)))
  exact ⟨w,e,(through_iff.mpr f).change v.symm⟩

end Continuum.Preparation.Batch.Grove
end
