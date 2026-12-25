import Continuum.PathResources

/-! # Extending a path constrained by a small set of possible levels -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}

abbrev Levels (P : Type) [Preorder P] (θ ρ : Cardinal.{0}) := Index ρ → Level P θ ρ

structure Normal (p : P) (h : Index ρ) (B : Levels P θ ρ) : Prop where
  good : ∀ i < h, Good p i (B i)
  same : ∀ i j, i ≤ j → j < h → Equal p i (B i) (B j)

variable {B : Levels P θ ρ}

theorem Normal.down (g : Normal p h B) (l : q ≤ p) : Normal q h B :=
  ⟨fun i d => (g.good i d).down l,fun i j u t => (g.same i j u t).down l⟩

def Reaches (p : P) (h : Index ρ) (B : Levels P θ ρ) (x : Path P ρ) :=
  ∀ i < h, Through p i (B i) x

theorem Reaches.down (g : Reaches p h B x) (l : q ≤ p) : Reaches q h B x :=
  fun i t => (g i t).down l

theorem Reaches.change (g : Reaches p h B x) (m : Agree p h x y) : Reaches p h B y :=
  fun i t => (g i t).change (m.cut t.le)

variable {R : Index ρ → P → Prop}

def Fits (p : P) (B : Levels P θ ρ) (x : Path P ρ) (R : Index ρ → P → Prop) :=
  ∀ q ≤ p, ∀ i, R i q → Through q i (B i) x

def Few (p : P) (θ : Cardinal.{0}) (R : Index ρ → P → Prop) :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ S : Set (Index ρ), #S < θ ∧ ∀ s ≤ r, ∀ i, R i s → i ∈ S

/-- Shrink the cone until the least upper bound of the possible
requirements is stable. If it is not attained, completeness at this
short level gives an extension. -/
theorem fit_bound (g : Normal p h B) (t : i < h)
    (v : Fits p B x R) (low : ∀ j q, R j q → j ≤ i)
    (f : Few p θ R) :
    ∃ q ≤ p, ∃ j ≤ i, Through q j (B i) x ∧ ∀ r ≤ q, ∀ k, R k r → k ≤ j := by
  obtain ⟨q,l,S,sz,cov⟩ := f p le_rfl
  let A := {j | ∃ r ≤ q, ∀ s ≤ r, ∀ k, R k s → k ≤ j}
  have top : i ∈ A := ⟨q,le_rfl,fun s _ k => low k s⟩
  obtain ⟨j,⟨r,d,b⟩,min⟩ := wellFounded_lt.has_min A ⟨i,top⟩
  have ji := le_of_not_gt (min i top)
  have rp := d.trans l
  by_cases e : ∃ s ≤ r, R j s
  · obtain ⟨s,k,m⟩ := e
    have y := v s (k.trans rp) j m
    exact ⟨s,k.trans rp,j,ji,(g.same j i ji t s (k.trans rp) x).mp y,
      fun z u => b z (u.trans k)⟩
  have later (a) (k : a ≤ r) (u) (w : u < j) : ∃ s ≤ a, ∃ z, R z s ∧ u < z := by
    by_contra! no
    exact min u ⟨a,k.trans d,no⟩ w
  have sh : Short θ j := by
    refine ⟨S ∩ Iio j,(mk_le_mk_of_subset inter_subset_left).trans_lt sz,
      fun _ u => u.2,?_⟩
    intro u w
    obtain ⟨s,k,z,m,y⟩ := later r le_rfl u w
    exact ⟨z,⟨cov s (k.trans d) z m,(b s k z m).lt_of_ne (by rintro rfl; exact e ⟨s,k,m⟩)⟩,y.le⟩
  refine ⟨r,rp,j,ji,(g.good i t) j ji sh r rp x ?_,b⟩
  intro u w
  apply Through.dense
  intro a k
  obtain ⟨s,y,z,m,o⟩ := later a k u w
  have sr := y.trans k
  have sp := sr.trans rp
  have atz := (g.same z i ((b s sr z m).trans ji) t s sp x).mp (v s sp z m)
  exact ⟨s,y,atz.cut o.le⟩

end Continuum.Preparation.Batch.Grove
end
