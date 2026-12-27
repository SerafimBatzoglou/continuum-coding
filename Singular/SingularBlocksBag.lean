import SingularBlocksGood
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Blocks
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open Ordinal
open First (bounded guard noBound band)

open SmallName Internal Value
open BooleanTest.Game (left_at right_at)
open SmallName.Compiled (t_and t_mem)
variable {P : Type} [Preorder P] [Nonempty P] {p : P}
    {β : Ordinal.{0}} {n : ℕ} {μ : Cardinal.{0}}

theorem gather (inf : ℵ₀ ≤ κ) (sm : β.card ≤ κ) (p : P)
    (h : ∀ γ < β, ω < γ → ∃ w : Candidates κ P, Good n γ w p) :
    ∃ w : Candidates κ P, Good (n+1) β w p := by
  have ex (i : β.ToType) : ∃ w : Candidates κ P,
      ω < i.toOrd.val → Good n i.toOrd.val w p := by
    by_cases e : ω < i.toOrd.val
    · obtain ⟨w,a⟩ := h _ i.toOrd.property e
      exact ⟨w,fun _ => a⟩
    exact ⟨⟨_,BoolSet.packed inf (smallEmpty inf)⟩,fun m => (e m).elim⟩
  choose f d using ex
  let y := family (Subtype.val ∘ f)
  have a : Packed κ y :=
    Packed.of_family inf _ ((mk_toType β).le.trans sm) (fun i => (f i).property)
  refine ⟨⟨y,a⟩,?_⟩
  intro q l α k o b v e t m
  rw [low,truth_or]
  apply right_at
  rw [truth,all_at]
  intro x
  apply (imp_at ..).mpr
  intro r u mem
  rw [truth_imp,t_mem]
  apply (imp_at ..).mpr
  intro z j om
  apply Value.regular
  intro s g
  have cut := mem_subst (eq_refl _ _) (Value.down _ u e) mem
  rw [ground_eq] at cut
  obtain ⟨v',b',i,e'⟩ := (family_mem ..).mp cut s (g.trans j)
  have de := b'.trans g
  have dl := de.trans (j.trans u)
  have xw : ω < i.toOrd.val :=
    lt_of_mem (mem_subst (Value.down _ dl t) e' (Value.down _ de om))
  refine ⟨v',b',?_⟩
  apply BoolSet.witnessAt _ _ _ (f i).val
  · rw [add_some,m]
    exact family_entry (Subtype.val ∘ f) i v'
  exact d i xw v' (dl.trans l) _ _ _ _ _ e' (Value.down _ dl t) rfl

theorem bag (inf : ℵ₀ ≤ κ) (p : P) (o : ω < β) (sm : β.card ≤ κ)
    (l : β < (apex n).ord) : ∃ w : Candidates κ P, Good n β w p := by
  induction n generalizing β with
  | zero =>
    obtain ⟨κ',h⟩ := finiteGap (δ := index 0) p (by
      simpa only [index,Nat.cast_zero,mul_zero,aleph_zero,ord_aleph0] using o) l
    exact small 0 inf sm h
  | succ n ih =>
    rcases lt_or_ge (apex n).ord β with b|b
    · obtain ⟨κ',h⟩ := finiteGap (δ := index (n+1)) p (by rw [indexNext]; exact b) l
      exact small _ inf sm h
    exact gather inf sm p fun γ k a => ih a ((card_le_card k.le).trans sm) (k.trans_le b)

end Singular.Wide.Blocks
end
