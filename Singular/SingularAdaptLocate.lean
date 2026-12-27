import SingularAdaptReport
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

/-- Different domain and graph witnesses are allowed on different conditions. -/
def Locates (σ : Projection R (Board (panel D))) (F : O → Path R) (f : Path R)
    (a : O) (r : R) :=
  legal σ f r ∧ ∀ s ≤ r, ∃ t ≤ s, ∃ d M, Report σ F f a d M t

def ListAt (σ : Projection R (Board (panel D))) (F : O → Path R) (r : R) :=
  ∀ x < top.ord, Locates σ F (F x) x r

theorem Means.of_dense (l : a < limit.ord)
    (m : ∀ s ≤ r, ∃ t ≤ s, Means σ f a t) : Means σ f a r := by
  refine ⟨l,fun s k j n => ?_⟩
  let b := BooleanTest.pull σ (Board.names (panel D) (token a) j n)
  change (f j n).atCond s ↔ b.atCond s
  constructor
  · intro e
    apply b.regular
    intro u v
    obtain ⟨t,g,h⟩ := m u (v.trans k)
    exact ⟨t,g,(h.2 t le_rfl j n).mp (Value.down _ (g.trans v) e)⟩
  intro e
  apply Value.regular
  intro u v
  obtain ⟨t,g,h⟩ := m u (v.trans k)
  exact ⟨t,g,(h.2 t le_rfl j n).mpr (b.down (g.trans v) e)⟩

theorem locate (q : Exact σ) (l : a < limit.ord)
    (prev : ∀ x < a, x < top.ord → Means σ (F x) x r)
    (e : Locates σ F f a r) : Means σ f a r := by
  apply Means.of_dense l
  intro s k
  obtain ⟨t,o,b,h⟩ := refineAt q e.1 k
  obtain ⟨v,p,d,N,c⟩ := e.2 t (o.trans k)
  have same := c.sound q (h.down p)
    (fun x u => (prev x (u.trans_le c.1) (u.trans_le c.2.1)).down (p.trans (o.trans k)))
  exact ⟨v,p.trans o,same ▸ h.down p⟩

theorem ListAt.all (q : Exact σ) (e : ListAt σ F r) (u : x < top.ord) :
    Means σ (F x) x r := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    exact locate q (u.trans below) (fun z v w => ih z v w) (e x u)

theorem ListAt.find (q : Exact σ) (e : ListAt σ F r) (u : a < limit.ord)
    (h : Locates σ F f a r) : Means σ f a r :=
  locate q u (fun _ _ l => e.all q l) h

theorem listedAt (q : Exact σ) (l : a < limit.ord) (r : R) :
    Locates σ (path σ) (path σ a) a r :=
  ⟨q.1 _ r,fun s _ => ⟨s,le_rfl,_,_,proper q l s⟩⟩

theorem complete (q : Exact σ) (r : R) : ListAt σ (path σ) r :=
  fun _ l => listedAt q (l.trans below) r


end Singular.Signal.Adapt
end
