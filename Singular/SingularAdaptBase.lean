import SingularAdaptBoardSize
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

theorem adjustSize (i : ℵ₀ ≤ κ) : #(Adjust κ) ≤ 2 ^ κ := by
  let T := Next κ × Set (Ix κ)
  let f : Adjust κ → {g : Set T // #g ≤ κ} := fun p => ⟨p.graph,Order.lt_succ_iff.mp p.small⟩
  have inj : Function.Injective f := by
    rintro ⟨x,_,_⟩ ⟨y,_,_⟩ e
    have eq : x = y := congrArg Subtype.val e
    subst y
    rfl
  have a := i.trans (cantor κ).le
  apply (mk_le_of_injective inj).trans
  apply Preparation.bounded a
  · rw [← power_mul,mul_eq_self i]
  · apply Iteration.ListName.prod a ((mk_ord_toType _).le.trans (Order.succ_le_iff.mpr (cantor κ)))
    rw [mk_set,show #(Ix κ) = κ from mk_ord_toType _]

theorem adjustHits (i : ℵ₀ ≤ κ) (z : #J ≤ 2 ^ κ) :
    Nonempty (Hits (Adjust κ) (Order.succ κ) J) := by
  obtain ⟨e⟩ : Nonempty (J ↪ Set (Ix κ)) := (le_def _ _).mp (by
    rw [mk_set,show #(Ix κ) = κ from mk_ord_toType _]; exact z)
  let F (k : Next κ) (x : J) := Value.close fun p : Adjust κ => (k,e x) ∈ p.graph
  refine ⟨⟨F,?_,?_⟩⟩
  · intro k x y p h g
    obtain ⟨a,l,m⟩ := h p le_rfl
    obtain ⟨b,d,n⟩ := g a l
    exact e.injective (b.single (d m) n)
  intro x p
  obtain ⟨q,l,k,m⟩ := Adjust.hit i p (e x)
  exact ⟨q,l,k,fun t d => ⟨t,le_rfl,d m⟩⟩

def right (P R : Type) [Preorder P] [Preorder R] : Projection (P × R) R where
  proj p := p.2
  mono _ _ h := h.2
  lift p q l := ⟨(p.1,q),⟨le_rfl,l⟩,le_rfl⟩

theorem productClosed (a : ShortClosed ρ P) (b : ShortClosed ρ R) :
    ShortClosed ρ (P × R) := (Projection.left_closed _ b).closed a

abbrev Base (κ : Cardinal.{0}) := (Start × Adjust (width 1)) × Adjust κ
abbrev Source (κ : Cardinal.{0}) (J : Type) := (Forest J × Adjust (width 1)) × Adjust κ

theorem lowSplit (h : width 1 ≤ κ) : Split (Base κ) (width 1) :=
  ⟨infinite 1,Start,_,_,_,OrderIso.prodAssoc _ _ _,initial.data.small,
    productClosed (Adjust.closed (infinite 1))
      (shorter (Order.succ_le_succ h) (Adjust.closed ((infinite 1).trans h)))⟩

theorem highSplit (h : width 2 ≤ τ) (l : τ ≤ κ) : Split (Base κ) τ :=
  ⟨(infinite 2).trans h,_,_,_,_,OrderIso.refl _,
    Board.times ((infinite 2).trans h)
      ((initial.data.small.trans (increasing (Nat.lt_succ_self 1)).le).trans h)
      ((factor_size 1).trans h),
    shorter (Order.succ_le_succ l) (Adjust.closed (((infinite 2).trans h).trans l))⟩

end Singular.Signal.Adapt
end
