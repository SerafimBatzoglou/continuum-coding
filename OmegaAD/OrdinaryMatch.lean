import OmegaAD.Recognition

/-! In V a proposed set really is the set of decoded positions,
including when used to the left of membership. -/
noncomputable section
namespace OmegaAD.Projection.V
open Continuum Value Language Logic Forcing Literal
variable {n : ℕ} {X : Literal.V} {u : Aux → Literal.V}

def accepts (n : ℕ) (X : Literal.V) (u : Aux → Literal.V) :=
  (compareBits n).eval (· ∈ ·) (fill height.toZFSet X u)

theorem unpacked :
    accepts n X u ↔
      Checks.Subset belongs (u .y) height.toZFSet ∧ (input X u).guard.atCond () ∧
      (Equal (trace (u .y)) (decode n (trace X))).atCond () := by
  rw [accepts,compareBits,Matrix.eval_and,Matrix.eval_subset,Matrix.eval_and]
  apply and_congr Iff.rfl
  exact (and_congr
    (matrix (guardTest free initial).raw (fill height.toZFSet X u) rfl)
    (matrix (checkBits n).raw (fill height.toZFSet X u) rfl)).trans (bits (input X u) n ())

theorem undo {Y : Literal.V} {A : Forcing.Name Unit}
    (h : Checks.Subset belongs Y height.toZFSet) (m : (Equal (trace Y) A).atCond ()) :
    Y = write A := by
  apply ZFSet.ext
  intro x
  constructor
  · intro k
    obtain ⟨i,rfl⟩ := Literal.member (h x k)
    exact ZFSet.mem_range.mpr ⟨⟨i,(eq_at.mp m () le_rfl i).mp k⟩,rfl⟩
  · intro k
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp k
    exact (eq_at.mp m () le_rfl i.val).mpr i.property

theorem exact_set (h : accepts n X u) :
    u .y = write (decode n (trace X)) := undo (unpacked.mp h).1 (unpacked.mp h).2.2

def choose (n : ℕ) (X : Literal.V) : Aux → Literal.V :=
  let z := decode n (trace X)
  args ⟨z,z,z,z⟩

theorem chosen (n : ℕ) (X : Literal.V) : accepts n X (choose n X) := by
  apply unpacked.mpr
  refine ⟨subset_write _,(exact_graph X _).ge () trivial,?_⟩
  change (Equal (trace (write _)) _).atCond ()
  rw [trace_write,eq_at]
  exact fun _ _ _ => Iff.rfl

end OmegaAD.Projection.V
