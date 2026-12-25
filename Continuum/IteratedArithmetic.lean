import Continuum.AdjustmentGeneric

/-! # The actual finite iteration of adjustments and its internal alephs -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open BooleanTest Iteration.Final
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {m n : ℕ}

variable {i j : ℕ}

theorem start : StageData Unit 0 := by
  refine ⟨mk_le_aleph0,fun _ h => (Nat.not_lt_zero _ h).elim,?_,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩
  intro j l J sz
  obtain ⟨e⟩ : Nonempty (J ↪ Index (height j)) := (le_def _ _).mp (by
    rw [Nat.eq_zero_of_le_zero l] at sz ⊢
    exact sz.trans_eq (mk_ord_toType _).symm)
  exact ⟨fun k x => Value.const _ (e x = k),fun _ _ _ _ a b =>
    e.injective (Eq.trans a (Eq.symm b)),fun x p => ⟨p,le_rfl,e x,rfl⟩⟩

theorem StageData.next (s : StageData P i) : StageData (Step s) (i+1) := by
  refine ⟨Step.size s,?_,?_,?_⟩
  · intro j l
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · exact Step.next_preserved s
    · exact Step.earlier_preserved s ((height_le _).trans (increasing.monotone lt))
        (s.preserved _ lt)
  · intro j l I sz
    rcases l.eq_or_lt with rfl|lt
    · exact Step.collapsed s sz
    · exact (s.collapsed j (Nat.le_of_lt_succ lt) I sz).map (Hits.transfer (Step.prior s))
  · intro j l
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · exact Step.arithmetic s
    · exact Step.keep s ((height_le j).trans (increasing.monotone lt.le)) (s.arithmetic j lt)

theorem StageData.all (s : StageData P i) (l : j ≤ i) : Preserved P (height (j+1)) := by
  rcases l.eq_or_lt with rfl|lt
  · exact project_preserved (Step.prior s) (fun x => ⟨⟨x,⊤⟩,rfl⟩) (Step.next_preserved s)
  · exact s.preserved j lt

/-- The levels and the collapses below them may survive even when
subsequent forcing has changed the lower power sets. -/
structure AdjustedLevels (P : Type) [Preorder P] (i : ℕ) : Prop where
  preserved : ∀ j ≤ i, Preserved P (height (j+1))
  collapsed : ∀ j ≤ i, ∀ I : Type, #I ≤ width j → Nonempty (Hits P (height j) I)

theorem StageData.levels (s : StageData P i) : AdjustedLevels P i :=
  ⟨fun _ l => s.all l,s.collapsed⟩

open Fol
variable [Nonempty P]

theorem AdjustedLevels.inside (s : AdjustedLevels P i) (l : j ≤ i) (x : Obj P) :
    ordinalValue x ⊓ SmallName.Internal.small x (ground P (height j).ord) = x ∈ᴮ ground P (height (j+1)).ord := by
  apply successor_from_covers ((height_le j).trans_lt (Order.lt_succ _)) (s.preserved _ l)
  intro a lt p
  have bound : #(Order.succ a).ToType ≤ width j := by
    rw [mk_toType,Ordinal.card_le_iff]
    exact (isSuccLimit_ord (height_reg j).unct.le).succ_lt lt
  obtain ⟨h⟩ := s.collapsed j l _ bound
  exact h.cover _ p

theorem AdjustedLevels.identify (s : AdjustedLevels P i) (l : j ≤ i+1)
    (v : Translate.Env P m) (x : Fin m) :
    evalF v (level j x) = get v x =ᴮ ground P (height j).ord := by
  induction j generalizing m with
  | zero =>
    rw [level,height]
    exact zero_value (get v x)
  | succ j ih =>
    rw [level,SmallName.Internal.select v (ground P (height j).ord) _ _
      (fun y => ih (by omega) (DVec.cons y v) 0)]
    exact nextF_of (s.inside (j := j) (by omega)) _ _ _ rfl

theorem AdjustedLevels.gch (s : AdjustedLevels P i) (j : ℕ) (lt : j ≤ i)
    (lists : Enumerates P (height j) (height (j+1))) :
    boolean_realize_sentence (_root_.V (Value P)) (powerEq j (j+1)) = ⊤ := by
  rw [powerEq_by j (j+1) (κ := height j) (μ := height (j+1))
    (fun y => s.identify (by omega) (DVec.cons y DVec.nil) 0)
    (fun y => s.identify (by omega)
      (DVec.cons y (DVec.cons (ground P (height j).ord) DVec.nil)) 0)]
  have low : SmallName.Internal.compare (ground P (height (j+1)).ord)
      (bv_powerset (ground P (height j).ord)) = ⊤ :=
    diagonal (fun k => s.collapsed j lt _ (Order.lt_succ_iff.mp (Index.small k)))
  rw [compare_upper lists,low,inf_top_eq]

theorem StageData.inside (s : StageData P i) (l : j ≤ i) (x : Obj P) :
    ordinalValue x ⊓ SmallName.Internal.small x (ground P (height j).ord) = x ∈ᴮ ground P (height (j+1)).ord :=
  s.levels.inside l x

theorem StageData.identify (s : StageData P i) (l : j ≤ i+1)
    (v : Translate.Env P m) (x : Fin m) :
    evalF v (level j x) = get v x =ᴮ ground P (height j).ord :=
  s.levels.identify l v x

theorem StageData.gch (s : StageData P i) (j : ℕ) (lt : j < i) :
    boolean_realize_sentence (_root_.V (Value P)) (powerEq j (j+1)) = ⊤ :=
  s.levels.gch j lt.le (s.arithmetic _ lt)

/-- A single order obtained by taking precisely i successive
partial-function steps. At each prefix the target is the current
power set and both cardinals are computed in that prefix. -/
inductive Iterated : ℕ → (Q : Type) → [Preorder Q] → Prop
  | zero : Iterated 0 Unit
  | succ {k : ℕ} {Q : Type} [Preorder Q] (s : StageData Q k) :
      Iterated k Q → Iterated (k+1) (Step s)

theorem iteration (i : ℕ) : ∃ (Q : Type) (_ : Preorder Q) (_ : Nonempty Q),
    Iterated i Q ∧ StageData Q i := by
  induction i with
  | zero => exact ⟨Unit,_,inferInstance,.zero,start⟩
  | succ k ih =>
    obtain ⟨Q,r,u,it,s⟩ := ih
    exact ⟨Step s,_,inferInstance,.succ s it,s.next⟩

theorem adjustments (n : ℕ) :
    ∃ (Q : Type) (_ : Preorder Q) (_ : Nonempty Q), Iterated n Q ∧ #Q ≤ width n ∧
      (∀ j ≤ n+1, ∀ {k : ℕ} (v : Translate.Env Q k) (x : Fin k),
        evalF v (level j x) = get v x =ᴮ ground Q (height j).ord) ∧
      (∀ j < n, boolean_realize_sentence (_root_.V (Value Q)) (powerEq j (j+1)) = ⊤) ∧
      (Large.Inamdar23 → Large.Inamdar29 → ∀ δ, Large.Supercompact δ → Large.Survives δ Q) := by
  obtain ⟨Q,r,u,it,s⟩ := iteration n
  exact ⟨Q,r,u,it,s.small,fun _ l => s.identify l,s.gch,fun a b _ h => Large.preserves a b h
    (DenseSize.of_size s.small) (width_lt (a _ h) _)⟩

end Continuum.Preparation.Batch
end
