import Continuum.NodeProjection
import Continuum.TopTableForcing

/-! # Tuple ranks and left addition at two successive adjusted heights -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
variable {P R : Type} [Preorder P] [Preorder R] {κ τ : Cardinal.{0}} {I : Type}
    {p q : P} {a c d : R} {U : Set R}

open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
open Grove TableOrder Function.Embedding
variable {m n : ℕ}

theorem height_strict : StrictMono height :=
  strictMono_nat_of_lt_succ fun i => (height_le i).trans_lt (Order.lt_succ _)

theorem shift_lt (t : Index (height (m+1))) :
    (height m).ord + Index.rank t < (height (m+1)).ord := by
  rw [Cardinal.lt_ord,Ordinal.card_add,card_ord]
  exact add_lt_of_lt (height_reg m).unct.le (height_strict (Nat.lt_succ_self m))
    (Cardinal.lt_ord.mp (Index.rank_lt t))

def shift (m : ℕ) : Index (height (m+1)) ↪ Address (height m) (height (m+1)) where
  toFun t :=
    let lt := shift_lt t
    ⟨Index.ofOrd _ lt,by rw [Index.rank_ofOrd]; exact le_self_add⟩
  inj' := by
    intro x y e
    apply Index.rank_inj
    apply add_left_cancel (a := (height m).ord)
    simpa only [Index.rank_ofOrd] using
      congrArg (fun t : Address (height m) (height (m+1)) => Index.rank t.val) e

@[simp] theorem shift_rank (x : Index (height (m+1))) :
    Index.rank (shift m x).val = (height m).ord + Index.rank x := by
  exact Index.rank_ofOrd (shift_lt x)

def predicate (m : ℕ) :
    Index (height (m+1)) × Fin 3 × Index (height m) × Index (height m) ↪
      Address (height m) (height (m+1)) :=
  let A := Packing.coord (height_reg m).unct.le
  let f := Packing.lift (height_strict (Nat.lt_succ_self m)).le
  (prodMap (Function.Embedding.refl _) (prodMap (Packing.three (height_reg m).unct.le)
    (prodMap f f))).trans ((A.pair (A.pair (A.pair A))).rank.trans (shift m))

def labels (m : ℕ) : Node (height m) (height (m+1)) ↪ Index (height (m+1)) :=
  nodeCode (height_reg m).unct.le (height_strict (Nat.lt_succ_self _)).le

def topBits (m : ℕ)
    (L : Index (height (m+2)) → Levels P (height m) (height (m+1))) :
    Address (height (m+1)) (height (m+2)) → Value P :=
  Function.extend (predicate (m+1))
    (fun z => bits (labels m) (L z.1) z.2.1 z.2.2.1 z.2.2.2) (fun _ => ⊥)

theorem topBits_at (L : Index (height (m+2)) → Levels P (height m) (height (m+1)))
    (j k u v) : topBits m L (predicate (m+1) (j,k,u,v)) = bits (labels m) (L j) k u v :=
  (predicate (m+1)).injective.extend_apply _ _ _

end Continuum.Preparation.Batch
end
