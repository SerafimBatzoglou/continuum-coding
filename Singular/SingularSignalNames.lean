import SingularSignalCombine
noncomputable section
open scoped Flypitch bSet
namespace Singular.Signal
open Continuum Cardinal Value Set
local notation "Ix" => Continuum.Index
variable {P R I : Type} [Preorder P] [Preorder R] {π : Projection R P}
    {r : R} {p : P} {ρ : Cardinal.{0}}

local notation "H₁" => Continuum.Index ℵ₁

open BooleanTest (lit)
variable {L : (Fin 4 → I) → ℕ → Value P}

namespace Board
variable {p q r : Board L} {x y : I} {a b : H₁}

def names (L : Data I P) : Matrix I (Board L) :=
  fun x a u => close fun p => x ∈ p.s ∧ a ∈ p.d ∧ p.node x a = u

theorem here (h : x ∈ p.s) (e : a ∈ p.d) :
    (names L x a (p.node x a)).atCond p := fun q l =>
  ⟨q,le_rfl,Ext.more l h,Ext.longer l e,Ext.prior l _ h _ e⟩

theorem read {n : ℕ} (h : x ∈ p.s) (e : a ∈ p.d) (v : (names L x a n).atCond p) :
    p.node x a = n := by
  obtain ⟨q,l,_,_,k⟩ := v p le_rfl
  exact (Ext.prior l _ h _ e).symm.trans k

theorem enter (cl : SingularProduct.Through ℵ₀ P) (p : Board L) (s : Set I)
    (hs : s.Countable) (a : H₁) :
    ∃ q ≤ p, s ⊆ q.s ∧ a ∈ q.d := by
  obtain ⟨t,k,e,_,_⟩ := add p (p.tiny.union hs) subset_union_left
  obtain ⟨q,l,m,d,_⟩ := extend cl t a
  exact ⟨q,l.trans k,subset_union_right.trans (e.ge.trans m.ge),d⟩

theorem unique {n m : ℕ} (u : (names L x a n).atCond p)
    (v : (names L x a m).atCond p) : n = m := by
  obtain ⟨q,l,h,e,d⟩ := u p le_rfl
  exact d.symm.trans (read h e (Value.down _ l v))

theorem total (cl : SingularProduct.Through ℵ₀ P) (p : Board L) (x : I) (a : H₁) :
    ∃ q ≤ p, ∃ n, (names L x a n).atCond q := by
  obtain ⟨q,l,k,e⟩ := enter cl p {x} (countable_singleton _) a
  exact ⟨q,l,_,here (k (mem_singleton _)) e⟩

theorem consistent (cl : SingularProduct.Through ℵ₀ P) : Coherent (names L) := by
  intro x y a b le p i j k u v m n
  obtain ⟨q,l,h,d⟩ := enter cl p {x,y} (by simp) b
  have hx : x ∈ q.s := h (by simp)
  have hy : y ∈ q.s := h (by simp)
  have g := q.lower le d
  have e := (read hx d (Value.down _ l m)).trans (read hy d (Value.down _ l n)).symm
  exact (read hx g (Value.down _ l u)).symm.trans
    ((q.trace x hx y hy b d e a le).trans (read hy g (Value.down _ l v)))

theorem separate (cl : SingularProduct.Through ℵ₀ P) (p : Board L) {x y : I}
    (ne : x ≠ y) :
    ∃ q ≤ p, ∃ a, ∃ u v, u ≠ v ∧ (names L x a u).atCond q ∧
      (names L y a v).atCond q := by
  obtain ⟨t,l,h,_⟩ := enter cl p {x,y} (by simp) p.ceiling
  obtain ⟨q,k,j,d,f⟩ := extend cl t t.ceiling
  have hx : x ∈ q.s := j.ge (h (by simp))
  have hy : y ∈ q.s := j.ge (h (by simp))
  exact ⟨q,k.trans l,t.ceiling,_,_,fun e => ne (f _ d
    (fun a => (belowCeiling a).false) hx hy e),here hx d,here hy d⟩

end Board
end Singular.Signal
end
