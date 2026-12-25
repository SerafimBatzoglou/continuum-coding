import Continuum.FullMeasure
import Continuum.IteratedArithmetic

/-! # Preservation of the original cardinal with measures on the full domains -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Large
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {δ ζ : Cardinal.{0}}
  {x y A B : Obj P}


open Preparation

omit [Nonempty P] in
theorem small_algebra_cc (h : #(Value P) < δ) : ChainCondition δ P := by
  intro a
  by_contra none
  have inj : Function.Injective (fun i => cone (a i)) := by
    intro i j e
    by_contra ne
    have t : (cone (a j)).atCond (a i) :=
      le_cone.mp (le_of_eq (show cone (a i) = cone (a j) from e))
    obtain ⟨q,b,c⟩ := t (a i) le_rfl
    exact none ⟨i,j,ne,q,b,c⟩
  exact h.not_ge ((mk_ord_toType _).symm.le.trans (mk_le_of_injective inj))

/-- All cardinals at and above the original δ survive. For every
such target we have a set name measuring the entire new domain. -/
structure SupercompactAfter (δ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] : Prop where
  uncountable : ℵ₀ < δ
  cards : ∀ ζ ≥ δ, Preserved P ζ
  measures : ∀ ζ ≥ δ, ∃ M : Obj P, FullMeasure δ ζ M

theorem Survives.after (s : Survives δ P) (rules : Fact3) (d : δ.IsInaccessible) :
    SupercompactAfter δ P := by
  refine ⟨d.aleph0_lt,rules.chain δ ⟨d.isRegular,d.aleph0_lt⟩ P (small_algebra_cc s.1),?_⟩
  intro ζ k
  obtain ⟨u⟩ := s.2 ζ k
  exact ⟨u.measure,u.on_full_domain d.aleph0_lt k⟩

theorem after_small {μ : Cardinal.{0}} (rules : Fact3) (a : Inamdar23) (b : Inamdar29)
    (h : Supercompact δ) (size : DenseSize μ P) (small : μ < δ) : SupercompactAfter δ P :=
  (preserves a b h size small).after rules (a _ h)

theorem batch_large (rules : Fact3) (a : Inamdar23) (b : Inamdar29)
    {n : ℕ} (s : Batch.StageData P n) (h : Supercompact δ) :
    Batch.height n < δ ∧ SupercompactAfter δ P :=
  ⟨(Batch.height_le n).trans_lt (Batch.width_lt (a _ h) n),
    after_small rules a b h (DenseSize.of_size s.small) (Batch.width_lt (a _ h) n)⟩

theorem tower_large (rules : Fact3) (a : Inamdar23) (b : Inamdar29)
    {n : ℕ} {k : 3 ≤ n+2} (t : TowerOutput k P) (h : Supercompact δ) :
    FiniteHeight.base (n+2) < δ ∧ SupercompactAfter δ P :=
  ⟨finite (a _ h) _,(t.preserves.large a b _ h).after rules (a _ h)⟩

end Continuum.Large
end
