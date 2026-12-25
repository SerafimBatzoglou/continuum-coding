import Continuum.ArithmeticSentence

/-! # The two steps of §11 and the cardinal-preserving case of the ideal corollary -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation
open Cardinal Value SmallName SmallName.Internal bSet Fol
open FiniteHeight (base)
open FiniteHeight.Template.Boolean
open FiniteHeight.Values (Jech615 Jech32)

variable {P : Type} [Preorder P] [Nonempty P] {δ ζ : Cardinal.{0}} {n m : ℕ}


open Large StationaryName

/-- The iteration forces a single closed arithmetic statement. The
original supercompact, when present, is still a cardinal with measures
on the full new domains. -/
theorem into_arithmetic (rules : Fact3) (n : ℕ) :
    ∃ (Q : Type) (_ : Preorder Q) (_ : Nonempty Q),
      Batch.Iterated (n+1) Q ∧ #Q ≤ Batch.width (n+1) ∧
      boolean_realize_sentence (_root_.V (Value Q)) (arithmeticTo n) = ⊤ ∧
      (Inamdar23 → Inamdar29 → ∀ δ, Supercompact δ →
        Batch.height (n+1) < δ ∧ SupercompactAfter δ Q) := by
  obtain ⟨Q,_,_,it,s⟩ := Batch.iteration (n+1)
  exact ⟨Q,_,_,it,s.small,s.adjusted,fun a b _ => batch_large rules a b s⟩

/-- The conclusion with the fixed formula chosen before forcing.
The same order and comparison work for every ground supercompact. -/
theorem after_arithmetic (rules : Fact3) (club : Jech113aOver) (mc : Jech615) (cb : Jech32)
    (h : 3 ≤ n+2)
    (arith : boolean_realize_sentence (_root_.V (Value Unit)) (arithmeticTo (n+1)) = ⊤) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), TowerOutput h R ∧
      (∀ p : R, BothOrders p (FiniteHeight.Unified.fixedMatrix h)) ∧
      LocalWellOrder R (n+1) (FiniteHeight.Unified.localOrder n h) ∧
      (Inamdar23 → Inamdar29 → ∀ δ, Supercompact δ →
        base (n+2) < δ ∧ SupercompactAfter δ R) := by
  obtain ⟨R,_,_,u,w⟩ := force_both_orders rules club mc cb h ((arithmetic_ground _).mp arith)
  exact ⟨R,_,_,u,w,holy_luecke mc cb u,fun a b _ => tower_large rules a b u⟩

/-- Over L the arithmetic holds initially. The antecedent is Gödel's
GCH theorem in that universe and the adjustment is omitted. -/
theorem successor_over_L (rules : Fact3) (club : Jech113aOver) (gch : GCH) (h : 3 ≤ n+2) :
    ∃ (R : Type) (_ : Preorder R) (_ : Nonempty R), Uncollapsed R ∧
      boolean_realize_sentence (_root_.V (Value R)) (powerEq 0 (n+2)) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value R)) (powerEq n (n+2)) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value R)) (powerEq (n+1) (n+2)) = ⊤ ∧
      DefinesIdeal R h := by
  obtain ⟨R,_,_,t⟩ := endpoint_gch rules club gch h
  exact ⟨R,_,_,t.preserves.cards,t.plateau _ (by omega),t.plateau _ (by omega),
    t.plateau _ (by omega),t.ideal⟩

end Continuum.Preparation
end
