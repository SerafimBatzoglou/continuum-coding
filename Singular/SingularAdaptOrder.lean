import SingularAdaptRead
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

def mapping (σ : Projection R (Board (panel D))) (a x y : O) (r : R) :=
  line a (table a) x y (σ.proj r).base

theorem unmixed (σ : Projection R (Board (panel D))) (l : a < limit.ord) (r : R) :
    Present (widthAt a) a (mapping σ a) r := by
  let π := compose σ (Board.head (panel D))
  have v := (survey l).full (π.proj r)
  refine ⟨fun k j => v.down (π.mono k) (π.mono j),fun k => v.small (π.mono k),?_,?_⟩
  · intro x u t k
    obtain ⟨p,o,y,h⟩ := v.left x u (π.proj t) (π.mono k)
    obtain ⟨s,m,b⟩ := π.lift t p o
    exact ⟨s,m,y,v.down (o.trans (π.mono k)) b h⟩
  intro y u t k
  obtain ⟨p,o,x,h⟩ := v.right y u (π.proj t) (π.mono k)
  obtain ⟨s,m,b⟩ := π.lift t p o
  exact ⟨s,m,x,v.down (o.trans (π.mono k)) b h⟩

theorem less_value {p : Ground} (l : b < limit.ord)
    (u : line b (table b) x y p) (v : line b (table b) z w p) (i j : O) :
    (lit (less b x z) (decide (i < j))).atCond p ↔ (y < w ↔ i < j) := by
  have t := survey l
  have c := t.full p
  have pos (e : y < w) : (less b x z).atCond p :=
    fun q k => ⟨q,le_rfl,y,w,c.down le_rfl k u,c.down le_rfl k v,e⟩
  have neg (e : ¬ y < w) : (less b x z).no.atCond p := by
    intro q k o
    obtain ⟨r,m,y',w',g,h,d⟩ := o q le_rfl
    obtain rfl := t.single _ _ _ _ (c.down le_rfl (m.trans k) u) g
    obtain rfl := t.single _ _ _ _ (c.down le_rfl (m.trans k) v) h
    exact e d
  by_cases a : i < j
  · rw [decide_eq_true a,iff_true_intro a,iff_true]
    exact ⟨fun h => Classical.byContradiction fun q => neg q _ le_rfl h,pos⟩
  rw [decide_eq_false a,iff_false_intro a,iff_false]
  exact ⟨fun h e => h _ le_rfl (pos e),neg⟩

theorem order_iff (q : Exact σ) (ef : Means σ f b r) (eg : Means σ g x r)
    (eh : Means σ h z r) (u : mapping σ b x y r) (v : mapping σ b z w r) (i j : O) :
    Read σ r f g h f 4 (decide (i < j)) ↔ (y < w ↔ i < j) := by
  rw [read_iff q ef eg eh ef]
  exact less_value ef.1 u v i j


end Singular.Signal.Adapt
end
