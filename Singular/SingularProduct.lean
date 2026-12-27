import Continuum.TreeProduct
import Continuum.BooleanLaws
/-! Direct Boolean bounds on names in a full product. No assumption of
    a chain condition at the singular successor. -/
namespace SingularProduct
open Continuum Cardinal Set
variable {κ μ : Cardinal.{0}} {P I : Type} [Preorder P]

def Through (μ : Cardinal.{0}) (P : Type) [Preorder P] : Prop :=
  ∀ {J : Type} (x : J → P), #J ≤ μ → Directed (· ≥ ·) x → ∃ p, ∀ j, p ≤ x j

theorem strictBound (reg : RegularHeight κ) (sz : #I < κ) (x : I → Index κ) :
    ∃ t, ∀ i, x i < t := by
  have nc : ¬ IsCofinal (range x) := fun co =>
    sz.not_ge (reg.cof_eq.ge.trans ((Order.cof_le co).trans mk_range_le))
  unfold IsCofinal at nc
  push Not at nc
  obtain ⟨i,hi⟩ := nc
  exact ⟨i,fun t => hi (x t) (mem_range_self _)⟩

theorem meet (cl : Through μ P) (inf : ℵ₀ ≤ μ) (sz : #I ≤ μ) (p : P)
    (E : I → P → Prop)
    (dense : ∀ i q, q ≤ p → ∃ r ≤ q, E i r)
    (down : ∀ i q r, r ≤ q → E i q → E i r) :
    ∃ r ≤ p, ∀ i, E i r := by
  have closed : ShortClosed μ P :=
    fun i f h => cl f (Index.small i).le h.directed_ge
  obtain ⟨e⟩ : Nonempty (I ↪ Index μ) := (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  let D (a : Index μ) (q : P) := ∀ i, e i = a → E i q
  have ex (a : Index μ) (q : P) (l : q ≤ p) : ∃ r ≤ q, D a r := by
    by_cases h : ∃ i, e i = a
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨r,k,t⟩ := dense i q l
      exact ⟨r,k,fun j eq => (e.injective eq).symm ▸ t⟩
    · exact ⟨q,le_rfl,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨f,dec,h⟩ := closed.sequence p D ex
  obtain ⟨r,k⟩ := cl f (mk_ord_toType _).le dec.directed_ge
  obtain ⟨j⟩ := Index.nonempty inf
  exact ⟨r,(k j).trans (h j).1,fun i => down i _ r (k (e i)) ((h _).2 i rfl)⟩

abbrev Full (F : ℕ → Type) := ∀ n, F n
abbrev Head (F : ℕ → Type) (n : ℕ) := ∀ j : Fin (n+1), F j.val
abbrev Tail (F : ℕ → Type) (n : ℕ) := ∀ j : {j // n < j}, F j.val
variable {F : ℕ → Type} [∀ n, Preorder (F n)] {n : ℕ}

def front (p : Full F) (n : ℕ) : Head F n := fun j => p j.val
def back (p : Full F) (n : ℕ) : Tail F n := fun j => p j.val
def replaceTail (p : Full F) (n : ℕ) (t : Tail F n) : Full F :=
  fun j => if h : n < j then t ⟨j,h⟩ else p j

omit [∀ n, Preorder (F n)] in
theorem headSize (inf : ℵ₀ ≤ μ) (size : ∀ j ≤ n, #(F j) ≤ μ) :
    #(Head F n) ≤ μ := by
  rw [mk_pi]
  apply (prod_le_prod (fun i : Fin (n+1) => #(F i.val)) (fun _ => μ) fun i => size i.val (Nat.le_of_lt_succ i.isLt)).trans
  rw [prod_const',mk_fintype]
  exact power_nat_le inf

theorem tailClosed (closed : ∀ j > n, Through μ (F j)) : Through μ (Tail F n) := by
  intro J x sz dir
  have ex (j : {j // n < j}) : ∃ p : F j.val, ∀ i, p ≤ x i j := by
    apply closed _ j.property (fun i => x i j) sz
    intro a b
    obtain ⟨c,u,v⟩ := dir a b
    exact ⟨c,u j,v j⟩
  choose p h using ex
  exact ⟨p,fun i j => h j i⟩

theorem block (reg : RegularHeight κ) (inf : ℵ₀ ≤ μ) (lt : μ < κ)
    (size : ∀ j ≤ n, #(F j) ≤ μ) (closed : ∀ j > n, Through μ (F j))
    (sz : #I ≤ μ) (p : Full F) (f : I → Index κ → Value (Full F))
    (single : ∀ q ≤ p, ∀ i a b, (f i a).atCond q → (f i b).atCond q → a = b) :
    ∃ q ≤ p, ∃ z, ∀ r ≤ q, ∀ i a, (f i a).atCond r → a < z := by
  let D (x : I × Head F n) (t : Tail F n) (a : Index κ) :=
    ∀ r ≤ p, front r n = x.2 → back r n ≤ t → ∀ b, (f x.1 b).atCond r → b = a
  let E (x : I × Head F n) (t : Tail F n) := ∃ a, D x t a
  have dense (x : I × Head F n) (t : Tail F n) (_ : t ≤ back p n) : ∃ u ≤ t, E x u := by
    by_cases h : ∃ r ≤ p, front r n = x.2 ∧ back r n ≤ t ∧ ∃ a, (f x.1 a).atCond r
    · obtain ⟨r,l,fr,bt,a,d⟩ := h
      refine ⟨_,bt,a,?_⟩
      intro s k fs bs b v
      have sr : s ≤ r := by
        intro j
        by_cases hj : n < j
        · exact bs ⟨j,hj⟩
        · exact (congrFun (fs.trans fr.symm) ⟨j,Nat.lt_succ_of_le (not_lt.mp hj)⟩).le
      exact single s k _ b a v ((f x.1 a).down sr d)
    · obtain ⟨o⟩ := Index.nonempty (inf.trans lt.le)
      exact ⟨t,le_rfl,o,fun s k a b c d => (h ⟨s,k,a,b,c,d⟩).elim⟩
  have down (x : I × Head F n) (s t : Tail F n) (l : t ≤ s) : E x s → E x t := by
    rintro ⟨a,u⟩
    exact ⟨a,fun r k fr br => u r k fr (br.trans l)⟩
  have small : #(I × Head F n) ≤ μ := by
    simp only [mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' sz (headSize inf size)).trans_eq (mul_eq_self inf)
  obtain ⟨t,k,d⟩ := meet (tailClosed closed) inf small (back p n) E dense down
  choose a ha using d
  obtain ⟨z,hz⟩ := strictBound reg (small.trans_lt lt) a
  let q := replaceTail p n t
  have qp : q ≤ p := by
    intro j
    by_cases h : n < j
    · simpa only [q,replaceTail,back,dite_eq_left h] using k ⟨j,h⟩
    · simp [q,replaceTail,h]
  refine ⟨q,qp,z,?_⟩
  intro r l i b v
  have br : back r n ≤ t := by
    intro j
    simpa only [q,replaceTail,back,dite_eq_left j.property] using l j.val
  exact (ha (i,front r n) r (l.trans qp) rfl br b v).trans_lt (hz _)

end SingularProduct
