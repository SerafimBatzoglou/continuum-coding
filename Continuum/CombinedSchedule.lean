import Continuum.CombinedKnaster
import Continuum.MeetingColumns

/-! # Scheduling every subset of K and recovering the two tagged branch values -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Preparation LevelTree
open StationaryName Blocks Final

variable {B : Set Mu} {X I J : Type} [LinearOrder I] {L : J → LevelTree ℵ₁}
    {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J}
    {D : Plan (groundTrees (WithCohen B X) e pick)}
variable {m n : ℕ}

open FiniteHeight (base Points)
abbrev JointBase (B : Set Mu) (m : ℕ) := WithCohen B (Output m × ℕ)

abbrev JointTrees (B : Set Mu) {L : Bottom m} (e : ∀ j, Numbered (L j)) :=
  groundTrees (JointBase B m) e (Final.pick m)

variable {T : Bottom m} {e₀ : ∀ j, Numbered (T j)} {D₀ : Plan (JointTrees B e₀)}
    {W : Entries D₀}

theorem choose_blocks (e₀ : ∀ j, Numbered (T j)) (height : 2 ≤ m)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) (pow : 2 ^ base m = base (m+1)) :
    ∃ D : Plan (JointTrees B e₀), ∃ W : Entries D, Writes D W := by
  have lt : K m < length m := FiniteHeight.strict (Nat.lt_succ_self _)
  refine schedule_bound (Final.regular m) (regK height).unct.le lt (large_power pow)
    (scheduled_size B height ch) _ ?_
  intro D
  have cc := cc_of_knaster regular_kappa.unct.le (knaster_total D ch)
  exact cc.bound.mono (FiniteHeight.mono height)

theorem tag_prefix (w : Writes D₀ W) (club : Jech113a) (height : 2 ≤ m)
    (cc : ChainCondition (ℵ_ 2) D₀.Cond) (b : Output m) (p : D₀.Cond) :
    StationaryAt (W b) ((D₀.restrictTo (initial (K m) b)).proj p) ↔
      StationaryAt (Blocks.full W b) p := by
  have c := wide_cc (ν := K m) cc (FiniteHeight.mono height)
  rw [← tag_iff_cc club (regK height) (D₀.prefix_cc (initial _ _) c),
    ← tag_iff_cc club (regK height) c]
  change (pull (D₀.restrictTo (initial (K m) b)) (Blocks.bit (W b) none)).atCond p ↔ _
  rw [← w.choices b none,w.side]
  rfl

theorem joint_size (D : Plan (JointTrees B e₀)) (height : 2 ≤ m)
    (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁) : DenseSize (length m) D.Cond := by
  let f : D.Cond → Code (JointBase B m) (Address m) := fun p => p.val.code
  choose r eq using fun x : range f => x.property
  have lt : K m < length m := FiniteHeight.strict (Nat.lt_succ_self _)
  have ub := (regK height).unct.trans lt
  have μ : ℵ₁ ≤ length m := succ_aleph0.ge.trans (Order.succ_le_iff.mpr ub)
  have sz := ListName.code_size μ (scheduled_size B height ch) (Blocks.size ub.le lt.le)
  refine ⟨range r,mk_range_le.trans ((mk_set_le _).trans sz),?_⟩
  exact fun p => ⟨_,mem_range_self (⟨f p,mem_range_self p⟩ : range f),
    Iteration.Raw.equiv (eq ⟨f p,mem_range_self p⟩)⟩

theorem branch_bits (w : Writes D₀ W) (indep : Independent ℵ₀ T) (split : ∀ j, (T j).Splitting)
    (b : Output m) (k : Option (Index (K m))) (v : Bool) :
    branchValue D₀.Cond (T (FiniteHeight.Tower.bottom m (b,k,v))) = lit (bit (Blocks.full W b) k) v := by
  have eq (p : D₀.Cond) :
      Nonempty (BranchDecisions (T (FiniteHeight.Tower.bottom m (b,k,v))) p) ↔
      (lit (bit (Blocks.full W b) k) v).atCond p := by
    refine (exact_branch indep split p (slot b k) v).trans ?_
    rw [Plan.selected,w.side]
    rfl
  apply Value.ext
  intro p
  constructor
  · exact fun h => Value.regular _ fun q l => by
      obtain ⟨r,rq,n⟩ := h q l
      exact ⟨r,rq,(eq r).mp n⟩
  · exact fun h q l => ⟨q,le_rfl,(eq q).mpr (Value.down _ l h)⟩

theorem read_block (w : Writes D₀ W) (indep : Independent ℵ₀ T) (split : ∀ j, (T j).Splitting)
    (b : Output m) (Y : Name (K m) D₀.Cond) (d : Value D₀.Cond) (p : D₀.Cond) :
    (selectRow T b Y d).atCond p ↔
    (∀ i, Same p (Y i) (Blocks.full W b i)) ∧ Same p d (StationaryName.tag (Blocks.full W b)) := by
  simp only [selectRow,all_at,branch_bits w indep split,reads_iff]
  exact ⟨fun h => ⟨fun i => h (some i),h none⟩,fun h k => by
    cases k with
    | none => exact h.2
    | some i => exact h.1 i⟩

end Continuum.Iteration.Prescribe
end
