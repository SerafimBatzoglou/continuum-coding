import SingularProduct
/-! Countable fusion bounds all shorter names at a singular successor. -/
namespace SingularProduct
open Continuum Cardinal Set
variable {K : Cardinal.{0}} {F : ℕ → Type} [∀ n, Preorder (F n)]

structure Ladder (K : Cardinal.{0}) (μ : ℕ → Cardinal.{0}) (F : ℕ → Type)
    [∀ n, Preorder (F n)] : Prop where
  inf : ∀ n, ℵ₀ ≤ μ n
  small : ∀ n, μ n < K
  cofinal : ∀ a < K, ∃ n, a < μ n
  size : ∀ n j, j ≤ n → #(F j) ≤ μ n
  closed : ∀ n j, n < j → Through (μ n) (F j)
  count : ∀ j, Through ℵ₀ (F j)

variable {μ : ℕ → Cardinal.{0}}

theorem fusion (h : Ladder K μ F) : Through ℵ₀ (Full F) := by
  intro J x sz dir
  have ex (j : ℕ) : ∃ p : F j, ∀ i, p ≤ x i j := by
    apply h.count j (fun i => x i j) sz
    intro a b
    obtain ⟨c,u,v⟩ := dir a b
    exact ⟨c,u j,v j⟩
  choose p l using ex
  exact ⟨p,fun i j => l j i⟩

theorem bounded (h : Ladder K μ F) {I : Type} (sz : #I ≤ K)
    (p : Full F) (f : I → Next K → Value (Full F))
    (one : ∀ q ≤ p, ∀ i a b, (f i a).atCond q → (f i b).atCond q → a = b) :
    ∃ q ≤ p, ∃ z, ∀ r ≤ q, ∀ i a, (f i a).atCond r → a < z := by
  have inf := (h.inf 0).trans (h.small 0).le
  have reg : RegularHeight (Order.succ K) :=
    ⟨isRegular_succ inf,inf.trans_lt (Order.lt_succ _)⟩
  obtain ⟨e⟩ : Nonempty (I ↪ Index K) := (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  let B (n : ℕ) := {i : I // Index.rank (e i) < (μ n).ord}
  have cap (n : ℕ) : #(B n) ≤ μ n := by
    let g (i : B n) : Index (μ n) := Index.ofOrd _ i.property
    have inj : Function.Injective g := by
      intro i j eq
      have le := congrArg Index.rank eq
      simp only [g,Index.rank_ofOrd] at le
      exact Subtype.ext (e.injective (Index.rank_inj le))
    exact (mk_le_of_injective inj).trans_eq (mk_ord_toType _)
  let E (n : ℕ) (q : Full F) :=
    ∃ z, ∀ r ≤ q, ∀ (i : B n) a, (f i.val a).atCond r → a < z
  have dense (n : ℕ) (q : Full F) (l : q ≤ p) : ∃ r ≤ q, E n r :=
    block reg (h.inf n) ((h.small n).trans (Order.lt_succ _)) (h.size n) (h.closed n)
      (cap n) q (fun i => f i.val) (fun r k i => one r (k.trans l) i.val)
  have down (n : ℕ) (q r : Full F) (l : r ≤ q) : E n q → E n r := by
    rintro ⟨z,m⟩
    exact ⟨z,fun s k => m s (k.trans l)⟩
  obtain ⟨q,k,eq⟩ := meet (fusion h) le_rfl mk_nat.le p E dense down
  choose a ha using eq
  obtain ⟨z,hz⟩ := strictBound reg (mk_nat.trans_lt reg.unct) a
  refine ⟨q,k,z,?_⟩
  intro r l i b v
  obtain ⟨n,m⟩ := h.cofinal _ (lt_ord.mp (Index.rank_lt (e i)))
  exact (ha n r l ⟨i,lt_ord.mpr m⟩ b v).trans (hz n)

/-- Same Boolean quantifiers as Paper I StationaryName.RegularIn. -/
def RegularIn (κ : Cardinal.{0}) (P : Type) [Preorder P] :=
  ∀ (α : Ordinal.{0}), α < κ.ord → ∀ p : P, ∀ f : α.ToType → Index κ → Value P,
    (∀ i, (⨆ j, f i j).atCond p) →
    (∀ q ≤ p, ∀ i j k, (f i j).atCond q → (f i k).atCond q → j = k) →
    ¬ ∀ j, (⨆ i, ⨆ k : Ici j, f i k.val).atCond p

theorem regular (h : Ladder K μ F) : RegularIn (Order.succ K) (Full F) := by
  intro α lt p f _ single cofinal
  have small : #α.ToType ≤ K :=
    (mk_toType α).le.trans (Order.lt_succ_iff.mp (lt_ord.mp lt))
  obtain ⟨q,l,z,k⟩ := bounded h small p f single
  obtain ⟨r,d,i,m⟩ := (Value.some_at ..).mp (cofinal z) q l
  obtain ⟨s,u,j,w⟩ := (Value.some_at ..).mp m r le_rfl
  exact j.property.not_gt (k s (u.trans d) i _ w)
end SingularProduct
