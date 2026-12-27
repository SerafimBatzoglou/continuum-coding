import SingularWideLimits
noncomputable section
open scoped Flypitch bSet
namespace Singular.Wide.Blocks
open Continuum Language Cardinal Godel
open Language.Matrix (add add_none add_some)
open Param (Slots Test key ask give phi)
variable {κ : Cardinal.{0}} {α : Type}

open Ordinal
open First (bounded guard noBound band)

def index (n : ℕ) : Ordinal.{0} := ω * n
def apex (n : ℕ) := band (index n)

theorem indexNext (n : ℕ) : index (n+1) = index n + ω := by
  simp only [index,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

theorem height (n : ℕ) : apex n = aleph (ω * (n+1 : Ordinal.{0})) := by
  rw [apex,First.band,← indexNext,index,Nat.cast_add,Nat.cast_one]

theorem singular (n : ℕ) : (apex n).IsSingular := First.bandSing _
theorem count (n : ℕ) : (apex n).ord.cof = ℵ₀ := First.bandCof _
theorem big (n : ℕ) : ℵ₀ < apex n := (count n).symm.trans_lt (singular n).cof_ord_lt
theorem increases (n : ℕ) : apex n < apex (n+1) := by
  exact (show apex n = aleph (index (n+1)) by rw [indexNext]; rfl).trans_lt
    (First.baseLt _)

def low : ℕ → {α : Type} → α → α → α → Language.Matrix α
  | 0, _, k, _, w => bounded k w
  | n+1, _, k, o, w =>
    (bounded k w).or (.all k ((Language.Matrix.mem (some o) none).imp
      (.ex (some w) (low n (some none) (some (some o)) none))))

def sentence (n : ℕ) : PiTwo (Unit ⊕ Param.Test) Reply :=
  ⟨(guard (ask (.inl false)) key).imp
    ((low n key (ask (.inl false)) (give .escape)).or phi.body)⟩

theorem same : sentence 0 = First.psi := rfl

theorem fail (n : ℕ) (k o w : α) (v : α → Z)
    (a : v k = (apex n).ord.toZFSet) (b : v o = Ordinal.omega0.toZFSet) :
    ¬ (low n k o w).eval belongs v := by
  induction n generalizing α with
  | zero => exact noBound (singular 0) k w v a
  | succ n ih =>
    rw [low,Language.Matrix.eval_or,Language.Matrix.eval_all]
    intro h
    have m : belongs (apex n).ord.toZFSet (v k) :=
      a.symm ▸ toZFSet_mem_toZFSet_iff.mpr (ord_lt_ord.mpr (increases n))
    have u := (h.resolve_left (noBound (singular _) k w v a)) _ m
    rw [Language.Matrix.eval_imp,Language.Matrix.eval_mem,add_some,b,add_none] at u
    have e : belongs Ordinal.omega0.toZFSet (apex n).ord.toZFSet :=
      toZFSet_mem_toZFSet_iff.mpr (by rw [← ord_aleph0]; exact ord_lt_ord.mpr (big n))
    have t := u e
    rw [Language.Matrix.eval_ex] at t
    obtain ⟨y,_,z⟩ := t
    exact ih (some none) (some (some o)) none (add (add v _ ) y) rfl b z

end Singular.Wide.Blocks
end
