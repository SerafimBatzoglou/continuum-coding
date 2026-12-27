import SingularOuter
import SingularCode
namespace SingularProduct
open Continuum Cardinal Ordinal Singular
theorem columns : Nonempty (Bits × ℕ ↪ Bits) := by
  apply (le_def _ _).mp
  simp only [mk_prod,Cardinal.lift_id,mk_nat,show #Bits = K from mk_ord_toType _]
  exact (mul_le_mul' le_rfl (aleph0_le_aleph _)).trans_eq (mul_eq_self (aleph0_le_aleph _))

theorem put (p : Cohen Bits Bool) (x : Bits) (b : Bool) (free : p.val x = none) :
    ∃ q ≤ p, q.val x = some b ∧ ∀ y, y ≠ x → q.val y = p.val y := by
  classical
  let q : Cohen Bits Bool := {
    val := Function.update p.val x (some b)
    fin := (p.fin.insert x).subset (by
      intro y h
      by_cases e : y = x
      · exact Or.inl e
      · exact Or.inr (by simpa [e] using h)) }
  have others (y) (e : y ≠ x) : q.val y = p.val y := by simp [q,e]
  refine ⟨q,?_,by simp [q],others⟩
  intro y m
  apply others
  intro e
  exact m (e ▸ free)

theorem disagree (e : Bits × ℕ ↪ Bits) (x y : Bits) (ne : x ≠ y) (p : Cohen Bits Bool) :
    ∃ q ≤ p, ∃ n, q.val (e (x,n)) = some true ∧ q.val (e (y,n)) = some false := by
  have f (x : Bits) : {n : ℕ | p.val (e (x,n)) ≠ none}.Finite := by
    have g : Function.Injective (fun n : ℕ => e (x,n)) :=
      fun _ _ h => congrArg Prod.snd (e.injective h)
    exact p.fin.preimage g.injOn
  obtain ⟨n,t⟩ := ((f x).union (f y)).exists_notMem
  have a : p.val (e (x,n)) = none := Classical.byContradiction fun u => t (Or.inl u)
  have b : p.val (e (y,n)) = none := Classical.byContradiction fun u => t (Or.inr u)
  have d : e (x,n) ≠ e (y,n) := fun u => ne (congrArg Prod.fst (e.injective u))
  obtain ⟨q,l,k,s⟩ := put p (e (x,n)) true a
  obtain ⟨r,u,v,w⟩ := put q (e (y,n)) false ((s _ d.symm).trans b)
  exact ⟨r,u.trans l,n,(w _ d).trans k,v⟩

def Distinguishes (e : Bits × ℕ ↪ Bits) (c : Bits → Bool) :=
  ∀ x y : Bits, x ≠ y → ∃ n, c (e (x,n)) = true ∧ c (e (y,n)) = false

theorem fresh {e : Bits × ℕ ↪ Bits} {c : Bits → Bool} (d : Distinguishes e c) :
    ∀ Y, ∃ z, Language.Checks.Subset Singular.mem z zero ∧ ¬ Singular.mem z Y := by
  let f (x : Bits) := {n : ℕ | c (e (x,n)) = true}
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    obtain ⟨n,a,b⟩ := d x y ne
    have m : n ∈ f y := eq ▸ (show n ∈ f x from a)
    exact Bool.false_ne_true (b.symm.trans m)
  have h := mk_le_of_injective inj
  rw [show #Bits = K from mk_ord_toType _,mk_set,mk_nat] at h
  apply (fresh_iff _).mpr
  rw [zero_card,Order.succ_le_iff]
  apply lt_of_le_of_ne h
  intro eq
  have w := lt_cof_ord_power (a := (ℵ₀ : Cardinal.{0})) le_rfl (b := 2) one_lt_two
  rw [← eq,ord_aleph,cof_omega isSuccLimit_omega0,cof_omega0] at w
  exact (lt_irrefl _ w)

end SingularProduct
