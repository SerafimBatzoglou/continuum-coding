import SingularEnumerates
/-! Closed power equalities on the very same preserving order. 'none' is
the singular predecessor, 'some n' the nth infinite cardinal. -/
noncomputable section
open scoped Flypitch bSet
namespace Singular.Powers
open Continuum SmallName Internal Value Cardinal Ordinal Preparation SingularProduct
open Fol bSet
variable {P : Type} [Preorder P] [Nonempty P] {T : Trees}

def target : Option ℕ → Cardinal.{0}
  | none => K
  | some n => aleph n
def coordinate : Option ℕ → bounded_formula L_ZFC 3
  | none => bd_equal (bd_var 0) (bd_var 2)
  | some n => Internal.level n 0

def equality (j : Option ℕ) : Fol.sentence L_ZFC :=
  bd_ex (bd_and Bound.limit
    (bd_ex (bd_and (nextF 0 1)
      (bd_ex (bd_and (coordinate j)
        (bd_ex (bd_and (bd_equal (bd_var 0) (Powerset (bd_var 1)))
          (bd_and (injects 0 2) (injects 2 0)))))))))

theorem targetEq (lev : FiniteLevels P) (j : Option ℕ) (x : Obj P) :
    evalF (Bound.three x (ground P (Order.succ K).ord) (ground P K.ord)) (coordinate j) =
      x =ᴮ ground P (target j).ord := by
  cases j with
  | none => rfl
  | some n =>
    exact level_of n (fun i _ => lev.successor _ (aleph0_le_aleph i))
      (Bound.three x (ground P (Order.succ K).ord) (ground P K.ord)) 0

theorem equalityValue (lev : FiniteLevels P) (j : Option ℕ) :
    let a := bv_powerset (ground P (target j).ord)
    let b := ground P (Order.succ K).ord
    boolean_realize_sentence (_root_.V (Value P)) (equality j) =
      Internal.compare a b ⊓ Internal.compare b a := by
  let k := ground P K.ord
  let b := ground P (Order.succ K).ord
  let a := ground P (target j).ord
  have step (y : Obj P) :
      evalF (DVec.cons y (DVec.cons k DVec.nil)) (nextF 0 1) = y =ᴮ b :=
    nextF_of (lev.successor K (aleph0_le_aleph _)) _ _ _ rfl
  unfold equality
  change evalF (P := P) DVec.nil _ = _
  rw [Internal.select _ k _ _ (Bound.limitEq lev)]
  rw [Internal.select _ b _ _ step]
  rw [Internal.select _ a _ _ (targetEq lev j)]
  rw [Internal.select _ (bv_powerset a) _ _ (fun _ => rfl)]
  unfold evalF
  rw [boolean_realize_bounded_formula_and]
  let v : Translate.Env P 4 := DVec.cons (bv_powerset a) (Bound.three a b k)
  exact congrArg₂ (· ⊓ ·) (injects_eq v 0 2) (injects_eq v 2 0)

theorem plateau [Nonempty (Visible T)] (h : Properties T) (gch : 2 ^ K = Order.succ K)
    (j : Option ℕ) :
    boolean_realize_sentence (_root_.V (Value (Visible T))) (equality j) = ⊤ := by
  have rng : ℵ₀ ≤ target j ∧ target j ≤ K := by
    cases j with
    | none => exact ⟨aleph0_le_aleph _,le_rfl⟩
    | some n => exact ⟨aleph0_le_aleph _,aleph_le_aleph.mpr (natCast_lt_omega0 n).le⟩
  obtain ⟨x,y⟩ := powerValues h gch _ rng.1 rng.2
  rw [equalityValue (levelsVisible h)]
  exact (congrArg₂ (· ⊓ ·) x y).trans (inf_top_eq _)

end Singular.Powers
end
