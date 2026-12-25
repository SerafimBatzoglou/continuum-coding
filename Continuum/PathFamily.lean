import Continuum.ExtendToLevel

/-! # Taking the union of compatible named prefixes -/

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

variable {D : I → Iio h → Value P} {Y : I → Iio h → Path P ρ} {u v : Iio h}

structure Family (p : P) (B : Levels P θ ρ) (D : I → Iio h → Value P)
    (Y : I → Iio h → Path P ρ) : Prop where
  valid : ∀ q ≤ p, ∀ a u, (D a u).atCond q → Through q u.val (B u.val) (Y a u)
  matchOn : ∀ q ≤ p, ∀ a b u v, (D a u).atCond q → (D b v).atCond q →
    Agree q (min u.val v.val) (Y a u) (Y b v)

def combine (D : I → Iio h → Value P) (Y : I → Iio h → Path P ρ) : Path P ρ :=
  fun i => Value.close fun q => ∃ a u, i < u.val ∧ (D a u).atCond q ∧ (Y a u i).atCond q

def request (D : I → Iio h → Value P) (i : Index ρ) (q : P) :=
  ∃ a u, u.val = i ∧ (D a u).atCond q

theorem Family.agrees (f : Family p B D Y) (l : q ≤ p) {a : I}
    (d : (D a u).atCond q) : Agree q u.val (combine D Y) (Y a u) := by
  intro i t r k
  constructor
  · intro m
    apply Value.regular
    intro s b
    obtain ⟨z,w,c,v,e,g,y⟩ := m s b
    have zq := w.trans (b.trans k)
    exact ⟨z,w,(f.matchOn z (zq.trans l) c a v u g
      (Value.down _ zq d) i (lt_min e t) z le_rfl).mp y⟩
  · intro m s w
    exact ⟨s,le_rfl,a,u,t,Value.down _ (w.trans k) d,Value.down _ w m⟩

theorem Family.fits (f : Family p B D Y) : Fits p B (combine D Y) (request D) := by
  rintro q l _ ⟨a,u,rfl,d⟩
  exact (f.valid q l a u d).change (f.agrees l d).symm

theorem Family.extend (f : Family p B D Y) (g : Normal p h B)
    (b : Bounded θ P) (small : #I < θ)
    (one : ∀ a u v q, (D a u).atCond q → (D a v).atCond q → u = v) (v : Iio h) :
    ∃ y, Through p v.val (B v.val) y ∧ ∀ q ≤ p, ∀ a u,
      (D a u).atCond q → Agree q (min u.val v.val) (Y a u) y := by
  have few : Few p θ (request D) := by
    intro q _
    obtain ⟨r,d,S,sz,m⟩ := b small D one q
    refine ⟨r,d,Subtype.val '' S,mk_image_le.trans_lt sz,?_⟩
    rintro s e _ ⟨a,u,rfl,w⟩
    exact mem_image_of_mem _ (m s e a u w)
  obtain ⟨y,t,w⟩ := fit_target g v.property f.fits (by
    rintro _ q ⟨a,u,rfl,d⟩
    exact u.property) few (by
      rintro _ q r l ⟨a,u,rfl,d⟩
      exact ⟨a,u,rfl,Value.down _ l d⟩)
  exact ⟨y,t,fun q l a u d => ((f.agrees l d).symm.cut (min_le_left _ _)).trans
    (w q l _ ⟨a,u,rfl,d⟩)⟩

end Continuum.Preparation.Batch.Grove
end
