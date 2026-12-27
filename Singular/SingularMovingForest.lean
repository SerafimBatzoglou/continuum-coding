import SingularCut
/-! Forest estimates for any sufficiently late ladder and any selected subforest.
The arbitrary small forcing is kept in the outer order. -/
noncomputable section
namespace SingularProduct.Moving
open Continuum Cardinal Set LevelTree
variable {κ θ ρ : Cardinal.{0}}
def Arithmetic (κ : Cardinal.{0}) := ∀ θ, ℵ₀ ≤ θ → θ ≤ κ → 2 ^ θ = Order.succ θ

theorem roots {a : Cardinal.{0}} (h : Arithmetic κ) (inf : ℵ₀ ≤ a)
    (l : a < κ) (X : Type) : Delta.FewRoots (Order.succ a) X := by
  apply Delta.successor_roots inf
  rw [← h _ inf l.le,← Cardinal.power_mul,mul_eq_self inf]

variable (S : Scale κ) {J : ℕ → Type}
    (T : ∀ n, J n → LevelTree (S.height n)) (B : ∀ n, Set (J n))

structure Forest : Prop where
  size : ∀ n, #(J n) ≤ S.width n
  split : ∀ n i, (T n i).Splitting
  closed : ∀ n i, NodeClosed (S.width n) (T n i)
  independent : ∀ n, Independent (S.width n) (T n)
  twin : ∀ n i, Twin (S.width n) (T n) i

abbrev Row (n : ℕ) := Product (S.width n) (T n) (B n)
abbrev Outer (Q X : Type) [Preorder Q] := Full (Row S T B) × Q × Cohen X Bool

namespace Scale
theorem wideLt (n : ℕ) : S.width n < κ := (Order.lt_succ _).trans (S.below n)
theorem htInf (n : ℕ) : ℵ₀ ≤ S.height n := ((S.wide n).trans (Order.lt_succ _)).le
include S in
theorem infκ : ℵ₀ ≤ κ := (S.htInf 0).trans (S.below 0).le
theorem reg (n : ℕ) : (S.width n).IsRegular := isRegular_succ (S.inf n)
theorem heightReg (n : ℕ) : RegularHeight (S.height n) :=
  ⟨isRegular_succ (S.wide n).le,(S.wide n).trans (Order.lt_succ _)⟩
theorem earlier {j n : ℕ} (l : j < n) : S.height j < S.width n :=
  (S.gap j).trans_le (S.increasing.monotone l)
theorem heightMono : Monotone S.height :=
  fun _ _ e => Order.succ_le_succ (S.increasing.monotone e)
end Scale

variable {S T}
theorem rowSize (h : Arithmetic κ) (g : Forest S T) (n : ℕ) :
    #(Row S T B n) ≤ S.height n :=
  localSize (S.wide n).le (h _ (S.wide n).le (S.wideLt n).le) (g.size n)

theorem smaller (h : Arithmetic κ) (g : Forest S T) (n j : ℕ) (l : j < n) :
    #(Row S T B j) ≤ S.width n :=
  (rowSize B h g j).trans (S.earlier l).le

theorem short (g : Forest S T) (n : ℕ) (l : ρ ≤ S.width n) :
    ShortClosed ρ (Row S T B n) := by
  intro i x dec
  exact Product.lower (S.reg n) (fun k _ => g.closed n k) x
    ((Index.small i).trans_le l) dec.directed_ge (S.htInf n)

theorem ladder (h : Arithmetic κ) (g : Forest S T) : Ladder κ S.height (Row S T B) where
  inf := S.htInf
  small := S.below
  cofinal a l := (S.reaches a l).imp fun _ k => k.trans (Order.lt_succ _)
  size _ j l := (rowSize B h g j).trans (S.heightMono l)
  closed _ j l := localClosed (S.earlier l) (S.reg j) (S.htInf j) (fun i _ => g.closed j i)
  count j := localClosed (S.wide j) (S.reg j) (S.htInf j) (fun i _ => g.closed j i)

variable {Q X : Type} [Preorder Q] {a : Cardinal.{0}}
theorem knaster (h : Arithmetic κ) (inf : ℵ₀ ≤ a) (l : a < κ)
    (sm : #Q ≤ Order.succ a) (X : Type) :
    PairKnaster (Order.succ (Order.succ a)) (Q × Cohen X Bool) :=
  PairKnaster.prod (Gaps.smallKnaster (inf.trans (Order.le_succ _)) rfl sm)
    (cohenKnaster (isRegular_succ inf) (roots h inf l X))

variable {B}
theorem missing (h : Arithmetic κ) (g : Forest S T) (n : ℕ) (i : J n) (away : i ∉ B n)
    (sm : #Q ≤ S.width n) (p : Outer S T B Q X) (D : BranchDecisions (T n i) p) : False :=
  forbidMissing (S.wide n).le rfl (smaller B h g n)
    ((ladder B h g).closed n) (knaster h (S.inf n) (S.lt n) sm X) (g.split n i) D
    (Product.single_cc (S.reg n) (roots h (S.inf n) (S.lt n) (J n)) rfl
      (g.independent n) away)

theorem noSecond (h : Arithmetic κ) (g : Forest S T) (n : ℕ) (i : J n)
    (sm : #Q ≤ S.width n) (p : Outer S T B Q X) (D : BranchDecisions (T n i) p)
    (b : (T n i).Node) (dec : D.D b.height b.val p) (inSupp : i ∈ (p.1 n).supp)
    (diff : Incompatible ((p.1 n).val i) b) : False :=
  forbidCone (S.heightReg n) (S.wide n).le rfl (smaller B h g n)
    ((ladder B h g).closed n) (knaster h (S.inf n) (S.lt n) sm X) (g.split n i) D b dec
    (conePair (S.wide n).le rfl (g.size n)
      (roots h (S.inf n) (S.lt n) (J n)) (g.twin n i) diff)
    fun _ l _ k => ⟨(l.1 n).1 inSupp,(l.1 n).2 i inSupp,k⟩

theorem unselected (h : Arithmetic κ) (g : Forest S T) (inf : ℵ₀ ≤ a)
    (l : Order.succ a < κ) (miss : ∀ n, S.width n ≠ Order.succ a)
    (sm : #Q ≤ Order.succ a) {L : LevelTree (Order.succ (Order.succ a))}
    (split : L.Splitting) (cc : ChainCondition (Order.succ (Order.succ a)) L.Node)
    {p : Outer S T B Q X} (D : BranchDecisions L p) : False := by
  obtain ⟨n,left,right⟩ := S.skipped l miss
  exact Gaps.noBranch (inf.trans (Order.le_succ _)) rfl
    (fun j e => (rowSize B h g j).trans (left j e))
    (fun j e => short B g j (right j e))
    (knaster h inf ((Order.lt_succ _).trans l) sm X) split cc D

end SingularProduct.Moving
end
