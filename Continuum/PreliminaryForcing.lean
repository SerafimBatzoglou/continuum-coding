import Continuum.AllShortPowers
import Continuum.AdjustedDomain
import Continuum.AdjustedRegularity
import Continuum.LargeApplications

/-! # The simultaneous arithmetic conclusions at the end of the adjustments -/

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


open Large Fol StationaryName

/-- One order for all the displayed arithmetic assumptions in §9.
All three comparisons refer to sets in that order's Boolean universe. -/
theorem preliminary (rules : Fact3) (n : ℕ) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P),
      Iterated (n+1) P ∧ #P ≤ width (n+1) ∧
      (∀ i ≤ n+1, ∀ {k : ℕ} (v : Translate.Env P k) (x : Fin k),
        evalF v (level i x) = get v x =ᴮ ground P (height i).ord) ∧
      (∀ i ≤ n, RegularIn (height (i+1)) P) ∧
      boolean_realize_sentence (_root_.V (Value P)) (arithmeticTo n) = ⊤ ∧
      (∀ i ≤ n+1, let a := ground P (height i).ord
                  let f := sequences P (height i)
                  SmallName.Internal.compare f a ⊓ SmallName.Internal.compare a f = ⊤) ∧
      (let a := ground P (height (n+1)).ord
       let f := bSet.functions (ground P (height n).ord) a
       SmallName.Internal.compare f a ⊓ SmallName.Internal.compare a f = ⊤) ∧
      (Inamdar23 → Inamdar29 → ∀ δ, Supercompact δ →
        height (n+1) < δ ∧ SupercompactAfter δ P) := by
  obtain ⟨P,_,_,it,s⟩ := iteration (n+1)
  exact ⟨P,_,_,it,s.small,fun i l => s.identify (Nat.le_succ_of_le l),fun i _ => it.regular i,
    s.adjusted,fun _ l => s.short_exponent l,s.predecessor (Nat.lt_succ_self n),
    fun a b _ => batch_large rules a b s⟩

end Continuum.Preparation.Batch
end
