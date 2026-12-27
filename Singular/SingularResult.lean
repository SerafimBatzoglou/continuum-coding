import SingularCones
import SingularSentence
import SingularReflection
namespace SingularProduct
open Continuum Cardinal Set LevelTree Ordinal
open Continuum.FiniteHeight (base)

def Arithmetic := ∀ i, 2 ^ base i = base (i + 1)
variable {J : ℕ → Type} (T : ∀ n, J n → LevelTree (ht n)) (B : ∀ n, Set (J n))
structure Forest : Prop where
  size : ∀ n, #(J n) ≤ width n
  split : ∀ n i, (T n i).Splitting
  closed : ∀ n i, NodeClosed (width n) (T n i)
  independent : ∀ n, Independent (width n) (T n)
  twin : ∀ n i, Twin (width n) (T n) i

abbrev Outer (X : Type) := Full (Row T B) × Cohen X Bool
theorem smaller (h : Arithmetic) (g : Forest T) (n j : ℕ) (l : j < n) :
    #(Row T B j) ≤ width n :=
  (localSize (widthInf j).le (h (2*j+1)) (g.size j)).trans
    (FiniteHeight.mono (show 2*j+2 ≤ 2*n+1 by omega))

theorem htReg (n : ℕ) : RegularHeight (ht n) := by
  have eq : Order.succ (width n) = ht n := FiniteHeight.succ (2*n+1)
  rw [← eq]
  exact ⟨isRegular_succ (widthInf n).le,(widthInf n).trans (Order.lt_succ _)⟩

theorem roots (h : Arithmetic) (n : ℕ) (X : Type) : Delta.FewRoots (width n) X := by
  unfold width
  rw [← FiniteHeight.succ]
  apply Delta.successor_roots (aleph0_le_aleph _)
  rw [FiniteHeight.succ,← h,← Cardinal.power_mul,mul_eq_self (aleph0_le_aleph _)]

theorem knaster (h : Arithmetic) (n : ℕ) (X : Type) : PairKnaster (ht n) (Cohen X Bool) := by
  have eq : Order.succ (width n) = ht n := FiniteHeight.succ (2*n+1)
  rw [← eq]
  intro I p big
  exact cohenKnaster (heightReg n) (roots h n X) p big

theorem actualLadder (h : Arithmetic) (g : Forest T) : Ladder Singular.K ht (Row T B) :=
  treeLadder T B g.size (fun n => h (2*n+1)) (fun n i _ => g.closed n i)

variable {X : Type}
theorem missing (h : Arithmetic) (g : Forest T) (n : ℕ) (i : J n) (away : i ∉ B n)
    (p : Outer T B X) (D : BranchDecisions (T n i) p) : False :=
  forbidMissing (widthInf n).le (FiniteHeight.succ (2*n+1)) (smaller T B h g n)
    ((actualLadder T B h g).closed n) (knaster h n X) (g.split n i) D
    (Product.single_cc (heightReg n) (roots h n (J n)) (FiniteHeight.succ (2*n+1))
      (g.independent n) away)

theorem noSecond (h : Arithmetic) (g : Forest T) (n : ℕ) (i : J n)
    (p : Outer T B X) (D : BranchDecisions (T n i) p) (b : (T n i).Node)
    (dec : D.D b.height b.val p) (inSupp : i ∈ (p.1 n).supp)
    (diff : Incompatible ((p.1 n).val i) b) : False :=
  forbidCone (htReg n) (widthInf n).le (FiniteHeight.succ (2*n+1)) (smaller T B h g n)
    ((actualLadder T B h g).closed n) (knaster h n X) (g.split n i) D b dec
    (conePair (widthInf n).le (FiniteHeight.succ (2*n+1)) (g.size n)
      (roots h n (J n)) (g.twin n i) diff)
    fun _ l _ k => ⟨(l.1 n).1 inSupp,(l.1 n).2 i inSupp,k⟩

theorem checked (h : Arithmetic) (g : Forest T) (X : Type) :
    RegularIn (ℵ_ (ω+1)) (Full (Row T B)) ∧
    ∀ n i (p : Outer T B X) (D : BranchDecisions (T n i) p),
        i ∈ B n ∧ ∀ b : (T n i).Node, D.D b.height b.val p →
          i ∈ (p.1 n).supp → Compatible ((p.1 n).val i) b := by
  rw [← succ_aleph]
  exact ⟨regular (actualLadder T B h g),fun n i p D =>
    ⟨Classical.byContradiction fun away => missing T B h g n i away p D,
     fun b dec m => Classical.byContradiction fun diff => noSecond T B h g n i p D b dec m diff⟩⟩
end SingularProduct
