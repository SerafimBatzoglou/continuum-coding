import Continuum.AdjustmentCovers

/-! # Forcing a finite interval of GCH with a single set order

The factors use partial functions on the successors of finite beths.
The tail after i factors is closed at the successor of beth i. At the
same cut the first i factors have size at most beth i. Thus the product
preserves this successor, while the previous coordinate has collapsed
beth i onto its intended predecessor. We compute the actual internal
initial ordinals before evaluating the closed sentences.
-/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {m n : ℕ}

open Fol

theorem inside {i : ℕ} (l : i ≤ n) (x : Obj (Forcing n)) :
    ordinalValue x ⊓ small x (ground (Forcing n) (height i).ord) =
      x ∈ᴮ ground (Forcing n) (height (i+1)).ord := by
  apply successor_from_covers ((height_le i).trans_lt (Order.lt_succ _))
    (heights_preserved n i)
  intro a lt p
  have bound : #(Order.succ a).ToType ≤ width i := by
    rw [mk_toType,Ordinal.card_le_iff]
    exact (isSuccLimit_ord (height_reg i).unct.le).succ_lt lt
  obtain ⟨h⟩ := hit l bound
  exact h.cover _ p

theorem identify {i : ℕ} (l : i ≤ n+1) (v : Translate.Env (Forcing n) m) (x : Fin m) :
    evalF v (level i x) = get v x =ᴮ ground (Forcing n) (height i).ord := by
  induction i generalizing m with
  | zero =>
    rw [level,height]
    exact zero_value (get v x)
  | succ i ih =>
    rw [level,SmallName.Internal.select v (ground (Forcing n) (height i).ord) _ _
      (fun y => ih (by omega) (DVec.cons y v) 0)]
    exact nextF_of (inside (n := n) (i := i) (by omega)) _ _ _ rfl

theorem gch (n : ℕ) (i : ℕ) (lt : i < n) :
    boolean_realize_sentence (_root_.V (Value (Forcing n))) (powerEq i (i+1)) = ⊤ := by
  rw [powerEq_by i (i+1) (κ := height i) (μ := height (i+1))
    (fun y => identify (by omega) (DVec.cons y DVec.nil) 0)
    (fun y => identify (by omega)
      (DVec.cons y (DVec.cons (ground (Forcing n) (height i).ord) DVec.nil)) 0)]
  rw [compare_upper (lists lt),lower lt.le,inf_top_eq]

theorem width_lt {δ : Cardinal.{0}} (h : δ.IsInaccessible) (i : ℕ) : width i < δ := by
  induction i with
  | zero => exact h.aleph0_lt
  | succ j ih => exact h.isStrongPrelimit ih

theorem finite_gch (n : ℕ) :
    ∃ (P : Type) (_ : Preorder P) (_ : Nonempty P), #P ≤ width n ∧
      (∀ i < n, boolean_realize_sentence (_root_.V (Value P)) (powerEq i (i+1)) = ⊤) ∧
      (Large.Inamdar23 → Large.Inamdar29 → ∀ δ, Large.Supercompact δ → Large.Survives δ P) :=
  ⟨Forcing n,_,inferInstance,size n,gch n,fun a b _ h => Large.preserves a b h
    (DenseSize.of_size (size n)) (width_lt (a _ h) _)⟩

end Continuum.Preparation.Batch
end
