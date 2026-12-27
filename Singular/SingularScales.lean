import SingularGap
/-! Arbitrarily late paired successors at every singular of countable
cofinality, and the cut used to protect all skipped widths. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Ordinal Set
variable {κ δ θ : Cardinal.{0}}

theorem succ_lt (s : κ.IsSingular) (l : θ < κ) : Order.succ θ < κ :=
  (Order.succ_le_iff.mpr l).lt_of_ne fun e => not_isSingular_succ θ (e.symm ▸ s)

theorem sequence (c : κ.ord.cof = ℵ₀) :
    ∃ f : ℕ → Cardinal.{0}, (∀ n, f n < κ) ∧ ∀ a < κ, ∃ n, a ≤ f n := by
  obtain ⟨s,h,z⟩ := Order.exists_cof_eq (Index κ)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ s) := Cardinal.eq.mp
    (mk_nat.trans (c.symm.trans ((Ordinal.cof_toType _).symm.trans z.symm)))
  let f n := (Index.rank (e n).val).card
  refine ⟨f,fun n => lt_ord.mp (Index.rank_lt _),?_⟩
  intro a l
  let i : Index κ := Index.ofOrd _ (ord_lt_ord.mpr l)
  obtain ⟨j,m,k⟩ := h i
  refine ⟨e.symm ⟨j,m⟩,?_⟩
  have b : Index.rank i ≤ Index.rank j :=
    k.eq_or_lt.elim (fun t => (congrArg _ t).le) (fun t => (Index.rank_lt_rank.mpr t).le)
  have d := Ordinal.card_le_card b
  simpa only [f,i,Index.rank_ofOrd,card_ord,Equiv.apply_symm_apply] using d

structure Scale (κ : Cardinal.{0}) where
  singular : κ.IsSingular
  countable : κ.ord.cof = ℵ₀
  prev : ℕ → Cardinal.{0}
  inf : ∀ n, ℵ₀ ≤ prev n
  lt : ∀ n, prev n < κ
  next : ∀ n, Order.succ (Order.succ (prev n)) ≤ prev (n+1)
  cof : ∀ a < κ, ∃ n, a ≤ prev n

def levels (δ : Cardinal.{0}) (f : ℕ → Cardinal.{0}) : ℕ → Cardinal.{0}
  | 0 => max (max ℵ₀ δ) (f 0)
  | n+1 => max (Order.succ (Order.succ (levels δ f n))) (f (n+1))

theorem late (s : κ.IsSingular) (c : κ.ord.cof = ℵ₀) (l : δ < κ) :
    ∃ S : Scale κ, δ ≤ S.prev 0 := by
  obtain ⟨f,b,k⟩ := sequence c
  let v := levels δ f
  have gt : ℵ₀ < κ := c.symm.trans_lt s.cof_ord_lt
  have inc (n : ℕ) : Order.succ (Order.succ (v n)) ≤ v (n+1) := le_max_left _ _
  have inf (n : ℕ) : ℵ₀ ≤ v n := by
    induction n with
    | zero => exact (le_max_left _ δ).trans (le_max_left _ _)
    | succ n ih => exact ih.trans ((Order.le_succ _).trans ((Order.le_succ _).trans (inc n)))
  have sm (n : ℕ) : v n < κ := by
    induction n with
    | zero => exact max_lt (max_lt gt l) (b 0)
    | succ n ih => exact max_lt (succ_lt s (succ_lt s ih)) (b _)
  have co (a) (h : a < κ) : ∃ n, a ≤ v n := by
    obtain ⟨n,r⟩ := k _ h
    exact ⟨n,r.trans (by cases n <;> exact le_max_right _ _)⟩
  exact ⟨⟨s,c,v,inf,sm,inc,co⟩,(le_max_right ℵ₀ _).trans (le_max_left _ _)⟩

namespace Scale
variable (S : Scale κ)
def width (n : ℕ) := Order.succ (S.prev n)
def height (n : ℕ) := Order.succ (S.width n)
theorem wide (n : ℕ) : ℵ₀ < S.width n := (S.inf n).trans_lt (Order.lt_succ _)
theorem below (n : ℕ) : S.height n < κ :=
  succ_lt S.singular (succ_lt S.singular (S.lt n))
theorem gap (n : ℕ) : S.height n < S.width (n+1) := (S.next n).trans_lt (Order.lt_succ _)
theorem increasing : StrictMono S.width :=
  strictMono_nat_of_lt_succ fun n => (Order.lt_succ _).trans (S.gap n)
theorem reaches (a : Cardinal.{0}) (l : a < κ) : ∃ n, a < S.width n := by
  obtain ⟨n,k⟩ := S.cof a l
  exact ⟨n,k.trans_lt (Order.lt_succ _)⟩
theorem skipped (l : θ < κ) (miss : ∀ n, S.width n ≠ θ) :
    ∃ n : ℕ, (∀ j < n, S.height j ≤ θ) ∧ ∀ j ≥ n, Order.succ θ ≤ S.width j := by
  classical
  have ex := S.reaches θ l
  refine ⟨Nat.find ex,?_,fun j k => (Order.succ_le_iff.mpr (Nat.find_spec ex)).trans
    (S.increasing.monotone k)⟩
  intro j k
  exact Order.succ_le_iff.mpr ((le_of_not_gt (Nat.find_min ex k)).lt_of_ne (miss j))
end Scale

end SingularProduct.Moving
end
