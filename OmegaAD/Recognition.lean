import OmegaAD.ClosedCopy

/-! A bounded positive test for a proposed decoded set. Its graph
variables and the proposed set will all be universally quantified
in the enlarged formula. -/
noncomputable section
open scoped Flypitch bSet
namespace OmegaAD.Projection
open Continuum Value Language Logic Forcing Space SmallName
variable {P : Type} [Preorder P] [Nonempty P] {p : P}

def decode (n : ℕ) (A : Name P) := track n (Read coords A)

def checkBits (n : ℕ) : Test paired initial (fun w _ => Equal w.Y (decode n w.A)) := by
  unfold Equal
  apply Test.all
  let j := Term.last paired initial
  exact (j.mem (.u .y)).bi (j.ixT (Term.numeral paired _ n)).readT

def compareBits (n : ℕ) : Matrix Port :=
  (Matrix.subset (.u .y) .height).and
    ((guardTest free initial).raw.matrix.and (checkBits n).raw.matrix)

theorem bits (w : World) (n : ℕ) (p : w.P) :
    (((guardTest free initial).raw.eval w Empty.elim).atCond p ∧
      ((checkBits n).raw.eval w Empty.elim).atCond p) ↔
      w.guard.atCond p ∧ (Equal w.Y (decode n w.A)).atCond p := by
  have h := (guardTest free initial).sound w p trivial ()
  rw [show ((guardTest free initial).raw.eval w Empty.elim).atCond p ↔ _ from h]
  exact ⟨fun ⟨m,t⟩ => ⟨m,((checkBits n).sound w p m ()).mp t⟩,
    fun ⟨m,t⟩ => ⟨m,((checkBits n).sound w p m ()).mpr t⟩⟩

namespace BV
open OmegaAD.Model SmallName.Internal bSet
variable {n : ℕ} {X : Obj P} {u : Aux → Obj P}

def accepts (n : ℕ) (X : Obj P) (u : Aux → Obj P) : Value P :=
  truth (compareBits n) (fill (K P) X u)

theorem unpacked :
    (accepts n X u).atCond p ↔
      (u .y ⊆ᴮ K P).atCond p ∧ (Boolean.input X u).guard.atCond p ∧
      (Equal (trace (u .y)) (decode n (trace X))).atCond p := by
  rw [accepts,compareBits,truth,inf_at]
  apply and_congr
  · rw [Matrix.subset,truth,subset_unfold']
    rfl
  rw [truth,inf_at]
  exact (and_congr
    (iff_of_eq (congrArg (fun v : Value P => v.atCond p)
      (Boolean.matrix (guardTest free initial).raw (fill (K P) X u) rfl)))
    (iff_of_eq (congrArg (fun v : Value P => v.atCond p)
      (Boolean.matrix (checkBits n).raw (fill (K P) X u) rfl)))).trans (bits (Boolean.input X u) n p)

theorem exact_set (h : (accepts n X u).atCond p) :
    (u .y =ᴮ write (decode n (trace X))).atCond p :=
  eq_trans (unpack (unpacked.mp h).1) (eq_write.mpr (unpacked.mp h).2.2)

def choose (n : ℕ) (X : Obj P) : Aux → Obj P :=
  let z := decode n (trace X)
  Boolean.args ⟨z,z,z,z⟩

theorem chosen (n : ℕ) (X : Obj P) (p : P) : (accepts n X (choose n X)).atCond p := by
  apply unpacked.mpr
  refine ⟨?_,(Boolean.exact_graph X _).ge p trivial,?_⟩
  · change (write _ ⊆ᴮ ground P height).atCond p
    rw [slots]
    exact (Coordinates.contained (Boolean.pts P) (decode n (trace X))).ge p trivial
  · apply eq_at.mpr
    change Same ((Boolean.pts P).trace ((Boolean.pts P).write _)) _ p
    rw [Coordinates.trace_write]
    exact fun _ _ _ => Iff.rfl

end BV
end OmegaAD.Projection
