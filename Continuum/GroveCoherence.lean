import Continuum.MixedLevels

/-! # Combining local readings of the tree levels below a limit -/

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

namespace Stage
variable {a c : Stage P θ ρ I} {S : Set (Stage P θ ρ I)} {b : I}

def Coherent (S : Set (Stage P θ ρ I)) :=
  ∀ a ∈ S, ∀ c ∈ S, a.height ≤ c.height → ∀ q ≤ a.first, ∀ l : q ≤ c.first, c.move q l ≤ a

def Later (p : P) (h : Index ρ) (S : Set (Stage P θ ρ I)) (b : I) :=
  ∀ q ≤ p, ∀ i < h, ∃ r ≤ q, ∃ a ∈ S, b ∈ a.support ∧ r ≤ a.first ∧ i < a.height

def Tracks (p : P) (i : Index ρ) (S : Set (Stage P θ ρ I)) (b : I) (T : Level P θ ρ) :=
  ∀ a ∈ S, b ∈ a.support → ∀ q ≤ p, q ≤ a.first → Equal q (min a.height i) (a.top b) T

theorem Coherent.compare (coh : Coherent S) (m : a ∈ S) (n : c ∈ S)
    (u : b ∈ a.support) (v : b ∈ c.support) (l : q ≤ a.first) (k : q ≤ c.first)
    (t : i ≤ a.height) (d : i ≤ c.height) : Equal q i (a.top b) (c.top b) := by
  rcases le_total a.height c.height with e|e
  · exact ((coh a m c n e q l k).same b u).cut t
  exact (((coh c n a m e q k l).same b v).cut d).symm

theorem Coherent.level (coh : Coherent S) (later : Later p h S b) (t : i < h) :
    ∃ T, Good p i T ∧ Tracks p i S b T := by
  let F (r : P) (T : Level P θ ρ) :=
    ∃ a ∈ S, b ∈ a.support ∧ r ≤ a.first ∧ i < a.height ∧ T = a.top b
  obtain ⟨T,w⟩ := mix (p := p) i F (by
    intro q l
    obtain ⟨r,d,a,m,v,k,e⟩ := later q l i t
    exact ⟨r,d,_,a,m,v,k,e,rfl⟩)
  refine ⟨T,Good.dense ?_,?_⟩
  · intro q l
    obtain ⟨r,d,V,⟨s,y,a,m,v,k,e,rfl⟩,eq⟩ := w q l
    exact ⟨r,d,(((a.good b v).down (y.trans k)).cut e.le).change eq.symm⟩
  intro c n u q l k
  apply Equal.dense
  intro r d
  obtain ⟨w',z,U,⟨s,y,a,m,v,f,e,rfl⟩,eq⟩ := w r (d.trans l)
  exact ⟨w',z,(coh.compare n m u v (z.trans (d.trans k)) (y.trans f)
    (min_le_left _ _) ((min_le_right _ _).trans e.le)).trans
      (eq.symm.cut (min_le_right _ _))⟩

theorem Coherent.levels (coh : Coherent S) (later : Later p h S b) :
    ∃ B, Normal p h B ∧ ∀ i < h, Tracks p i S b (B i) := by
  classical
  choose f g u using fun (i : Index ρ) (t : i < h) => coh.level later t
  let B (i : Index ρ) := if t : i < h then f i t else fun _ _ => ⊥
  have eq (i : Index ρ) (t : i < h) : B i = f i t := dite_eq_left t
  have tr (i) (t : i < h) : Tracks p i S b (B i) := by rw [eq i t]; exact u i t
  refine ⟨B,⟨fun i t => by rw [eq i t]; exact g i t,?_⟩,tr⟩
  intro i j l t
  apply Equal.dense
  intro q k
  obtain ⟨r,d,a,m,v,e,w⟩ := later q k j t
  have a1 := tr i (l.trans_lt t) a m v r (d.trans k) e
  have a2 := tr j t a m v r (d.trans k) e
  rw [min_eq_right (l.trans w.le)] at a1
  rw [min_eq_right w.le] at a2
  exact ⟨r,d,a1.symm.trans (a2.cut l)⟩

end Stage
end Continuum.Preparation.Batch.Grove
end
