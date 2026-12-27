import SingularAdaptOrder
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal.Adapt
open Continuum Value Cardinal Set Preparation Preparation.Batch BooleanTest
open Iteration.Prescribe (compose)
local notation "H₁" => Continuum.Index ℵ₁
local notation "Ix" => Continuum.Index
variable {P R I J S : Type} [Preorder P] [Preorder R] [Preorder S]
  {π : Projection R P} {p : P} {r : R} {θ ρ κ τ : Cardinal.{0}}
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "height" => Continuum.Preparation.Batch.height

open Singular.Wide.First (band bandSing bandCof baseLt step stepLt nextStep zeroStep reaches)
open StationaryName
open Diagram (O)
variable {n m : ℕ}

variable {a b d x y z : O}

variable {s : R}
open Diagram (Extra Present)
open Continuum.Index (rank ofOrd rank_lt rank_ofOrd rank_inj)

variable {D : Extra Ground} {σ : Projection R (Board (panel D))} {f g h i : Path R}
variable {F : O → Path R} {M : O → O → R → Prop} {w : O}

def ChecksOrder (σ : Projection R (Board (panel D))) (F : O → Path R)
    (f : Path R) (M : O → O → R → Prop) (r : R) :=
  ∀ ⦃x y z w t⦄, t ≤ r → M x y t → M z w t →
    Read σ t f (F x) (F z) f 4 (decide (y < w))

def Report (σ : Projection R (Board (panel D))) (F : O → Path R) (f : Path R)
    (a d : O) (M : O → O → R → Prop) (r : R) :=
  d ≤ a ∧ d ≤ top.ord ∧ Fits σ F f d r ∧ Present d a M r ∧ ChecksOrder σ F f M r

theorem Report.sound (q : Exact σ) (e : Means σ f b r) (u : ∀ x < d, Means σ (F x) x r)
    (m : Report σ F f a d M r) : b = a :=
by
  have hd := (fits_iff q e u).mp m.2.2.1
  subst d
  have t := unmixed σ e.1 r
  have g := m.2.2.2.1
  let N (x y : O) (s : R) := ∃ i, mapping σ b i x s ∧ M i y s
  apply Diagram.MatchAt.rigid (M := N) (r := r)
  constructor
  · rintro _ _ _ _ k l ⟨i,h,j⟩
    exact ⟨i,t.down k l h,g.down k l j⟩
  · rintro _ _ _ k ⟨i,h,j⟩
    exact ⟨(t.small k h).2,(g.small k j).2⟩
  · intro x l s k
    obtain ⟨v,o,i,f⟩ := t.right x l s k
    obtain ⟨w,j,y,a⟩ := g.left i (t.small (o.trans k) f).1 v (o.trans k)
    exact ⟨w,j.trans o,y,i,t.down (o.trans k) j f,a⟩
  · intro y l s k
    obtain ⟨v,o,i,f⟩ := g.right y l s k
    obtain ⟨w,j,x,a⟩ := t.left i (g.small (o.trans k) f).1 v (o.trans k)
    exact ⟨w,j.trans o,x,i,a,g.down (o.trans k) j f⟩
  rintro x y z w s k ⟨i,h,f⟩ ⟨j,v,b'⟩
  exact (order_iff q (e.down k) ((u i (g.small k f).1).down k)
    ((u j (g.small k b').1).down k) h v y w).mp (m.2.2.2.2 k f b')

theorem proper (q : Exact σ) (l : a < limit.ord) (r : R) :
    Report σ (path σ) (path σ a) a (widthAt a) (mapping σ a) r := by
  have e := path_exact σ l r
  have m := shortWidth l
  have u (x) (h : x < widthAt a) := path_exact σ ((h.trans_le m).trans below) r
  refine ⟨(valid l).small,m,(fits_iff q e u).mpr rfl,unmixed σ l r,?_⟩
  intro x y z w s k v t
  exact (order_iff q (e.down k) ((u x v.1).down k) ((u z t.1).down k) v t y w).mpr Iff.rfl


end Singular.Signal.Adapt
end
