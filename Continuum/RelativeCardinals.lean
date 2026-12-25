import Continuum.PreparedRows

/-! # All cardinals of the adjusted model survive the descending preparation -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}


open Set

open Fol TableOrder
open Grove (Levels bits moveTree)
open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
variable {m : ℕ}

variable {k : ℕ}

open Iteration.Prescribe (compose_cc)

local notation "δ" => height i
local notation "θ" => height (i+1)
local notation "ρ₀" => height (i+2)
local notation "μ₀" => height (m+2)
local notation "λ₀" => width (m+2)

open Grove (Tree Sprout ProductCC)

/-- The ground initial ordinal of κ is a cardinal on the cone at p.
Every smaller ground ordinal is equipotent to some smaller ground cardinal.
A partial surjection onto a nonempty ordinal suffices for collapse. -/
def CardinalAt (κ : Cardinal.{0}) (p : P) :=
  ∀ ν < κ, ∀ q ≤ p, ∀ f : Index ν → Index κ → Value P,
    (∀ r ≤ q, ∀ i x y, (f i x).atCond r → (f i y).atCond r → x = y) →
    ¬ ∀ y, (⨆ i, f i y).atCond q

def KeepsOver (π : Projection R P) :=
  ∀ κ > ℵ₀, ∀ r : R, CardinalAt κ (π.proj r) → CardinalAt κ r

/-- Math 512, More Notes on Forcing, Fact 3 (chain clause) in the P extension.
The quotient presentation is the one in Eskew, Theorem 1.21. -/
def Fact3Over : Prop :=
  ∀ (ρ : Cardinal.{0}), RegularHeight ρ →
    ∀ (P R : Type) [Preorder P] [Preorder R] [Nonempty P] [Nonempty R],
    ∀ π : Projection R P, Function.Surjective π.proj → RegularIn ρ P → π.QuotientCC ρ →
    ∀ κ ≥ ρ, ∀ r : R, CardinalAt κ (π.proj r) → CardinalAt κ r

theorem cardinal_at (h : Preserved P κ) (p : P) : CardinalAt κ p :=
  fun _ l _ _ f => no_partial h l f

theorem Hits.impossible {ν : Cardinal.{0}} (t : Hits P ν (Index κ)) (l : ν < κ)
    (h : CardinalAt κ p) : False := by
  apply h ν l p le_rfl t.R (fun q _ i x y => t.single i x y q)
  intro y
  apply (some_at ..).mpr
  intro q _
  exact t.onto y q

theorem finite_cardinal (it : Iterated n P) (h : CardinalAt κ p) (l : ℵ₀ < κ)
    (u : κ ≤ height (i+1)) (e : i ≤ n) : ∃ j ≤ i, κ = height (j+1) := by
  induction i with
  | zero =>
    exact ⟨0,le_rfl,u.antisymm (Order.succ_le_iff.mpr l)⟩
  | succ i ih =>
    rcases u.eq_or_lt with d|d
    · exact ⟨i+1,le_rfl,d⟩
    rcases le_or_gt κ (height (i+1)) with a|a
    · obtain ⟨j,k,t⟩ := ih a (by omega)
      exact ⟨j,by omega,t⟩
    obtain ⟨g⟩ := it.data.collapsed _ e (Index κ)
      ((mk_ord_toType _).le.trans (Order.lt_succ_iff.mp d))
    exact (g.impossible a h).elim

theorem Scope.keeps [Nonempty P] (s : Scope P m k) (rule : Fact3Over) :
    ∃ (A : Type) (_ : Preorder A) (_ : Nonempty A) (π : Projection P A),
      Iterated (m+2) A ∧ Function.Surjective π.proj ∧ π.QuotientCC μ₀ ∧ KeepsOver π := by
  obtain ⟨A,ord,σ,it,sur,cc⟩ := s.start
  have ne : Nonempty A := ⟨σ.proj (Classical.choice (inferInstance : Nonempty P))⟩
  refine ⟨A,ord,ne,σ,it,sur,cc,?_⟩
  intro κ h p a
  rcases le_total μ₀ κ with l|l
  · exact rule _ (height_reg (m+1)) _ _ σ sur (regular_in (height_reg _) (it.points _)) cc
      κ l p a
  obtain ⟨j,t,rfl⟩ := finite_cardinal it a h l (Nat.le_succ _)
  exact cardinal_at (s.levels.preserved j t) p

end Continuum.Preparation.Batch
end
