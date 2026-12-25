import Continuum.CountableLists

/-! # Retaining the original projection and the top power throughout the descent -/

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

structure Scope (P : Type) [Preorder P] (m k : ℕ) : Prop extends Basis P m k where
  lists : NoLists P
  density : DenseSize (width (m+2)) P
  start : ∃ (A : Type) (_ : Preorder A) (π : Projection P A),
    Iterated (m+2) A ∧ Function.Surjective π.proj ∧ π.QuotientCC (height (m+2))

namespace Scope

theorem advance (s : Scope P m k) (l : i+1 ≤ k)
    {G : Ranked R P (height (i+1))} (f : G.Fuses (width i))
    (cc : G.toProjection.QuotientCC (height (i+2))) (onto : Function.Surjective G.proj)
    (size : DenseSize (width (m+2)) R) : Scope R m (i+1) := by
  obtain ⟨A,ord,σ,it,g,t⟩ := s.start
  have h := l.trans s.cut
  have high := (s.pool _ h).widen cc (height_reg (m+1))
    (height_strict.monotone (Nat.succ_le_succ h))
  exact ⟨s.toBasis.advance l f cc,s.lists.lift f,size,A,ord,compose G.toProjection σ,it,
    g.comp onto,compose_cc t high⟩

theorem upper (s : Scope P m k) : Enumerates P (height (m+1)) (height (m+2)) := by
  obtain ⟨A,ord,σ,it,_,t⟩ := s.start
  exact it.keep_power (Nat.lt_succ_self _) s.density t

theorem upper_matrices (s : Scope P m k) (a : #I ≤ width (m+1)) (b : #J ≤ width (m+1)) :
    ListsBits P I J (height (m+2)) := by
  obtain ⟨h⟩ := s.collapsed (m+1) (Nat.le_succ _) _ (Iteration.ListName.prod (infinite _) a b)
  exact h.lists s.upper

theorem top (it : Iterated (m+2) P)
    {G : Ranked R (Grove.Stage P (height m) (height (m+1)) I) (height (m+1))}
    (f : G.Fuses (width m)) (onto : Function.Surjective G.proj)
    (size : DenseSize (width (m+2)) R)
    (cc : (compose G.toProjection (Grove.Stage.prior P (height m) (height (m+1)) I)).QuotientCC
      (height (m+2)))
    (cp : ∀ j ≤ m+1, ClosurePoints (height (j+1)) R) : Scope R m (m+1) := by
  let σ := compose G.toProjection (Grove.Stage.prior P (height m) (height (m+1)) I)
  have g := Grove.Stage.adjusted_fusion (I := I) it (show m ≤ m+2 by omega)
  refine ⟨⟨le_rfl,cp,?_,?_,?_⟩,(it.no_lists.lift g).lift f,size,P,_,σ,it,(Grove.Stage.onto (height_reg m)).comp onto,cc⟩
  · intro j t
    rcases t.eq_or_lt with rfl|l
    · exact (it.basis.pool (m+1) le_rfl).retain cc le_rfl (it.collect (m+1))
    have le := increasing.monotone (Nat.le_of_lt_succ l)
    exact f.collect le (g.collect le (it.collect _))
  · exact fun j t I sz => (it.data.collapsed j t I sz).map (Hits.transfer σ)
  exact fun j t => f.keep (height_strict t) (g.keep (height_strict t)
    (it.data.arithmetic j (t.trans_le (Nat.le_succ _))))

theorem arithmetic [Nonempty P] (s : Scope P m (k+1)) :
    boolean_realize_sentence (_root_.V (Value P)) (arithmeticTo k) = ⊤ := by
  apply (arithmetic_value _ _).mpr
  exact fun j t => s.levels.gch j (t.le.trans s.cut) (s.power j t)

end Scope

end Continuum.Preparation.Batch
end
