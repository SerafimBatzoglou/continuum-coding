import Continuum.MovingHeight
import Continuum.JointObstruction

/-! # Internal equality of the prescribed sets and destruction of any omitted tag -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName SmallName.Internal SmallName.Compiled bSet Language
open Assembly BooleanTest BooleanTest.Game
variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {B : Set Mu} {x y χ : Obj P}


open Preparation Limits

structure Prescribed (B : Set Mu) (P : Type) [Preorder P] [Nonempty P] : Prop where
  cards : Uncollapsed P
  sets : ∀ χ : Obj P, kSet P ∈ᴮ χ ≤ truthSet χ =ᴮ namedSet P B
  change : ∀ i ∉ B, ChangeAt P i

theorem Prescribed.no_martin (t : Prescribed B P) (h : B ≠ Set.univ) : Obstruction P := by
  have miss : ∃ i, i ∉ B := by
    by_contra! full
    exact h (Set.eq_univ_of_forall full)
  obtain ⟨i,u⟩ := miss
  exact (t.change i u).obstruction

theorem UniformAt.prescribed (u : UniformAt B P) (rules : Fact3)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) {π : Projection P (A.SplitOrder B)}
    (rel : π.QuotientCC ℵ₁) : Prescribed B P :=
  ⟨all_preserved ch rel rules,fun _ _ => u.sets (split_cc ch rel).collects,
    fun _ => changes_joint rules ch rel u⟩

theorem prescribed_basic (rules : Fact3) (B : Set Mu)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) :
    let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
    Prescribed B (CodingOrder B) ∧ ∀ X : Type, Prescribed B (WithCohen B X) := by
  let _ := nonempty_of_closed (P := A.SplitOrder B) aleph0_lt_aleph_one.le A.shortClosed
  obtain ⟨a,b⟩ := combined_exact B ch
  exact ⟨a.prescribed rules ch (singleLevels B ch).rel,fun X =>
    (b X).prescribed rules ch (product_quotient B X)⟩

theorem prescribed_mixture (rules : Fact3) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    {J : Type} {X I : J → Type} [∀ j, LinearOrder (I j)] [∀ j, WellFoundedLT (I j)]
    {T : ∀ j, Trees (WithCohen B (X j)) (I j)}
    (C : ChoiceName (A.SplitOrder B) J) (D : ∀ j, Plan (T j))
    (cc : ∀ j, (selectedTail (D j) (C.value j)).QuotientCC ℵ₁) :
    Prescribed B (Mixture C D) :=
  (mixed_exact C D ch cc).prescribed rules ch (mix_quotient C D cc)

end Continuum.Iteration.Prescribe
end
