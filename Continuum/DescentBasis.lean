import Continuum.QuotientPools

/-! # Preserving the adjusted levels and the remaining arithmetic at each descent step -/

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

structure Basis (P : Type) [Preorder P] (m k : ℕ) : Prop where
  cut : k ≤ m+1
  points : ∀ j ≤ m+1, ClosurePoints (height (j+1)) P
  collect : ∀ j ≤ m+1, CollectsAt (width j) P
  collapsed : ∀ j ≤ m+2, ∀ I : Type, #I ≤ width j → Nonempty (Hits P (height j) I)
  power : ∀ j < k, Enumerates P (height j) (height (j+1))

theorem Iterated.basis (it : Iterated (m+2) P) : Basis P m (m+1) :=
  ⟨le_rfl,fun j _ => it.points j,fun j _ => it.collect j,it.data.collapsed,
    fun j l => it.data.arithmetic j (by omega)⟩

namespace Basis

theorem levels (s : Basis P m k) : AdjustedLevels P (m+1) :=
  ⟨fun j l => points_preserve (height_reg j) (s.points j l),
    fun j l => s.collapsed j (by omega)⟩

theorem pool (s : Basis P m k) (j : ℕ) (l : j ≤ m+1) :
    Pools P (height j) (width j) (height (j+1)) :=
  Pools.at_height (fun b e => s.collect b (e.trans l))

theorem advance (s : Basis P m k) (l : i+1 ≤ k)
    {G : Ranked R P (height (i+1))} (f : G.Fuses (width i))
    (cc : G.toProjection.QuotientCC (height (i+2))) :
    Basis R m (i+1) := by
  have h := l.trans s.cut
  have pool := s.pool (i+1) h
  refine ⟨h,?_,?_,?_,?_⟩
  · intro j t
    rcases le_or_gt j i with d|d
    · exact f.points (height_strict.monotone (Nat.succ_le_succ d)) (s.points j t)
    exact lift_points (s.points j t) (pool.widen cc (height_reg j)
      (height_strict.monotone (Nat.succ_le_succ d)))
  · intro j t
    rcases le_or_gt j i with d|d
    · exact f.collect (increasing.monotone d) (s.collect j t)
    exact pool.retain cc (increasing.monotone d) (s.collect j t)
  · exact fun j t I sz => (s.collapsed j t I sz).map (Hits.transfer G.toProjection)
  exact fun j t => f.keep (height_strict t) (s.power _ (t.trans_le l))

theorem matrices (s : Basis P m k) (l : i < k)
    (a : #I < height (i+1)) (b : #J < height (i+1)) :
    ListsBits P I J (height (i+1)) := by
  have sz : #(I × J) ≤ width i :=
    Iteration.ListName.prod (infinite _) (Order.lt_succ_iff.mp a) (Order.lt_succ_iff.mp b)
  obtain ⟨h⟩ := s.collapsed i ((l.le.trans s.cut).trans (Nat.le_succ _)) _ sz
  exact h.lists (s.power _ l)

theorem short_maps (s : Basis P m k) (l : i ≤ k) (lt : #I < height i) :
    ListsMaps P I (Index (height i)) (height i) := by
  cases i with
  | zero => exact finite_lists lt le_rfl
  | succ i =>
    have lt' := (mk_ord_toType _).trans_lt (height_strict (Nat.lt_succ_self i))
    have h (b : Index (height (i+1))) : Nonempty (Hits P (height i) (Iio b)) :=
      s.collapsed i ((Nat.le_of_succ_le l).trans (s.cut.trans (Nat.le_succ _))) _
        (Order.lt_succ_iff.mp (Index.small b))
    obtain ⟨F,d⟩ := diagonal_codes h
    obtain ⟨z⟩ := Index.nonempty (height_reg i).unct.le
    exact (s.matrices l lt lt').maps d z

theorem resources (s : Basis P m k) (l : i ≤ k) : Grove.Resources P (height i) (height (i+1)) :=
  let pool := s.pool i (l.trans s.cut)
  ⟨pool.reg.aleph0_le,fun j => s.collapsed i ((l.trans s.cut).trans (Nat.le_succ _)) _
    (Order.lt_succ_iff.mp (Index.small j)),fun h => s.short_maps l h,pool.bounded⟩

theorem catalog (s : Basis P m k) (l : i < k) :
    ∃ B : Sheet.Catalog P (height (i+1)) (width i), Sheet.Complete B :=
  s.matrices l ((mk_ord_toType _).trans_lt (Order.lt_succ _))
    ((mk_ord_toType _).trans_lt (Order.lt_succ _))

end Basis

end Continuum.Preparation.Batch
end
