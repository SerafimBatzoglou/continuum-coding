import SingularAdaptTable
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

theorem below : top.ord < limit.ord := ord_lt_ord.mpr (Order.lt_succ _)

def token (a : O) : Token :=
  if h : a < limit.ord then ofOrd a h else ofOrd 0
    (lt_ord.mpr (by rw [Ordinal.card_zero]; exact lt_of_le_of_lt bot_le (Order.lt_succ _)))

theorem exactToken (l : a < limit.ord) : rank (token a) = a := by
  rw [token,dite_eq_left l,rank_ofOrd]

theorem fromToken (i : Token) : token (rank i) = i :=
  rank_inj (exactToken (rank_lt i))



def code (D : Extra Ground) (b x y z : O) : ℕ → Value Ground
  | 0 => Value.const Ground (widthAt b = 0)
  | 1 => Value.const Ground (widthAt b = (ℵ₀).ord)
  | 2 => Value.const Ground (widthAt b = top.ord)
  | 3 => Value.const Ground (NextOf x (widthAt b))
  | 4 => less b x y
  | k + 5 => D b x y z k

def panel (D : Extra Ground) : Signal.Data Token Ground :=
  fun i => code D (rank (i 0)) (rank (i 1)) (rank (i 2)) (rank (i 3))

variable {D : Extra Ground} {σ : Projection R (Board (panel D))}

def Means (σ : Projection R (Board (panel D))) (f : Path R) (a : O) (r : R) :=
  a < limit.ord ∧ Identifies σ r f (token a)

def legal (σ : Projection R (Board (panel D))) (f : Path R) (r : R) :=
  Branch σ (Board.names (panel D)) f r

def path (σ : Projection R (Board (panel D))) (a : O) :=
  branchName σ (Board.names (panel D)) (token a)

theorem Means.down {f : Path R} (e : Means σ f a r) (l : s ≤ r) : Means σ f a s :=
  ⟨e.1,fun t m => e.2 t (m.trans l)⟩

theorem path_exact (σ : Projection R (Board (panel D))) (h : a < limit.ord) (r : R) :
    Means σ (path σ a) a r := ⟨h,fun _ _ _ _ => Iff.rfl⟩

theorem refineAt {f : Path R} (q : Exact σ) (h : legal σ f r) (l : s ≤ r) :
    ∃ t ≤ s, ∃ a, Means σ f a t := by
  have hs : legal σ f s :=
    ⟨fun i u m => h.1 i u (m.trans l),fun i j e u m => h.2 i j e u (m.trans l)⟩
  obtain ⟨t,k,i,g,_⟩ := q.2.1 s f hs
  exact ⟨t,k,rank i,rank_lt i,by rwa [fromToken]⟩


end Singular.Signal.Adapt
end
