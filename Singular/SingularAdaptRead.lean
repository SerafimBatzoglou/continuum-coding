import SingularAdaptPanel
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

def Read (σ : Projection R (Board (panel D))) (r : R) (f g h i : Path R) (k : ℕ) (j : Bool) :=
  Eventually σ r ![f,g,h,i] k j

theorem Read.down {k : ℕ} {j : Bool} (e : Read σ r f g h i k j) (l : s ≤ r) :
    Read σ s f g h i k j := fun _ m => e _ (m.trans l)

theorem read_iff (q : Exact σ) (ef : Means σ f b r) (eg : Means σ g x r)
    (eh : Means σ h y r) (ei : Means σ i z r) (k : ℕ) (j : Bool) :
    Read σ r f g h i k j ↔ (lit (code D b x y z k) j).atCond (σ.proj r).base := by
  have e : ∀ n, Identifies σ r (![f,g,h,i] n) (![token b,token x,token y,token z] n) := by
    intro n
    fin_cases n
    · exact ef.2
    · exact eg.2
    · exact eh.2
    exact ei.2
  apply (q.2.2 _ _ _ e k j).trans
  change (lit (code D (rank (token b)) (rank (token x)) (rank (token y)) (rank (token z)) k)
    j).atCond (σ.proj r).base ↔ _
  rw [exactToken ef.1,exactToken eg.1,exactToken eh.1,exactToken ei.1]

def Fits (σ : Projection R (Board (panel D))) (F : O → Path R) (f : Path R) (d : O) (r : R) :=
  (d = 0 ∧ Read σ r f f f f 0 true) ∨
  (d = (ℵ₀).ord ∧ Read σ r f f f f 1 true) ∨
  (d = top.ord ∧ Read σ r f f f f 2 true) ∨
  ∃ y, NextOf y d ∧ Read σ r f (F y) f f 3 true

variable {F : O → Path R}

theorem Fits.down (m : Fits σ F f d r) (l : s ≤ r) : Fits σ F f d s := by
  rcases m with ⟨t,e⟩|⟨t,e⟩|⟨t,e⟩|⟨u,t,e⟩
  · exact .inl ⟨t,e.down l⟩
  · exact .inr (.inl ⟨t,e.down l⟩)
  · exact .inr (.inr (.inl ⟨t,e.down l⟩))
  exact .inr (.inr (.inr ⟨u,t,e.down l⟩))

theorem fits_iff (q : Exact σ) (e : Means σ f b r) (u : ∀ x < d, Means σ (F x) x r) :
    Fits σ F f d r ↔ d = widthAt b := by
  have c := read_iff q e e e e
  have z : Read σ r f f f f 0 true ↔ widthAt b = 0 := c 0 true
  have o : Read σ r f f f f 1 true ↔ widthAt b = (ℵ₀).ord := c 1 true
  have k : Read σ r f f f f 2 true ↔ widthAt b = top.ord := c 2 true
  have g (x : O) (l : x < d) : Read σ r f (F x) f f 3 true ↔ NextOf x (widthAt b) :=
    read_iff q e (u x l) e e 3 true
  constructor
  · rintro (⟨t,v⟩|⟨t,v⟩|⟨t,v⟩|⟨x,t,v⟩)
    · exact t.trans (z.mp v).symm
    · exact t.trans (o.mp v).symm
    · exact t.trans (k.mp v).symm
    exact t.unique ((g x t.2.2.1).mp v)
  rintro rfl
  rcases (valid e.1).tag with t|t|t|⟨x,h⟩
  · exact .inl ⟨t,z.mpr t⟩
  · exact .inr (.inl ⟨t,o.mpr t⟩)
  · exact .inr (.inr (.inl ⟨t,k.mpr t⟩))
  exact .inr (.inr (.inr ⟨x,h,(g x h.2.2.1).mpr h⟩))


end Singular.Signal.Adapt
end
