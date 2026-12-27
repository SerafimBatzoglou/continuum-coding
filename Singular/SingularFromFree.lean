import SingularResult
import SingularFamily
noncomputable section
namespace SingularProduct
open Cardinal Ordinal Set Continuum LevelTree Shift
open Continuum.FiniteHeight (base)

/-- External input at the single-tree level. In L use the complete free
    tree in Brodsky–Rinot's proof of Corollary 1.11. -/
def FreeInput := ∀ n, ∃ L : LevelTree (ht n),
  L.Normal ∧ L.Splitting ∧ NodeClosed (width n) L ∧ Free (width n) L ∧
  (∀ a, #(L.level a) ≤ width n) ∧ ∃ a, width n ≤ #(L.level a)

theorem shortPow (h : Arithmetic) (n : ℕ) (ν : Cardinal.{0}) (lt : ν < width n) :
    width n ^ ν ≤ width n := by
  have le : ν ≤ base (2*n) := by
    unfold width at lt
    rw [← FiniteHeight.succ] at lt
    exact Order.lt_succ_iff.mp lt
  apply (power_le_power_left (aleph0_pos.trans (widthInf n)).ne' le).trans
  unfold width
  rw [← h,← Cardinal.power_mul,mul_eq_self (aleph0_le_aleph _)]

theorem makeForest (h : Arithmetic) (src : FreeInput)
    (J : ℕ → Type) (cap : ∀ n, #(J n) ≤ width n) :
    ∃ T : ∀ n, J n → LevelTree (ht n), Forest T ∧ ∀ n i, (T n i).Normal := by
  choose L norm sp cl free thin ex using src
  choose a large using ex
  have embeddings (n : ℕ) : Nonempty (J n ↪ ↥((L n).level (a n))) :=
    (le_def _ _).mp ((cap n).trans (large n))
  let e (n) := Classical.choice (embeddings n)
  let r (n) (i : J n) : (L n).Node := ⟨(e n i).val,a n,(e n i).property⟩
  have sep (n) (i j : J n) (ne : i ≠ j) : Incompatible (r n i) (r n j) := by
    intro co
    exact ne ((e n).injective (Subtype.ext (congrArg Node.val (Node.same co rfl))))
  let c (n) (i : J n) : Cut (r n i) :=
    ⟨Classical.choice (Shift.iso (htReg n) _)⟩
  have all (n) : AllCones (width n) (L n) := by
    intro A sz u distinct
    exact spread (htReg n) (widthInf n).le (FiniteHeight.succ (2*n+1))
      (shortPow h n) (norm n) (free n) (thin n) sz u distinct
  refine ⟨fun n => family (c n) (norm n),?_,fun n i => (c n i).normal _⟩
  exact ⟨cap,fun n i => (c n i).split _ (sp n),fun n i => (c n i).complete _ (cl n),
    fun n => independent (c n) (norm n) (sep n) (all n),
    fun n => twins (c n) (norm n) (widthInf n).le (sep n) (all n)⟩

theorem reaches (x : Index Singular.K) : ∃ n, Index.rank x < (width n).ord := by
  obtain ⟨n,b⟩ := cofinal _ (lt_ord.mp (Index.rank_lt x))
  exact ⟨n+1,lt_ord.mpr (b.trans_le
    (FiniteHeight.mono (show 2*n+2 ≤ 2*(n+1)+1 by omega)))⟩

def rowOf (x : Index Singular.K) : ℕ := by
  classical
  exact Nat.find (reaches x)
abbrev Places (n : ℕ) := {x : Index Singular.K // rowOf x = n}
abbrev Labels (n : ℕ) := Places n × Bool

theorem labels (n : ℕ) : #(Labels n) ≤ width n := by
  classical
  have below (i : Places n) : Index.rank i.val < (width n).ord := by
    obtain ⟨x,hx⟩ := i
    change Index.rank x < (width n).ord
    rw [← hx]
    exact Nat.find_spec (reaches x)
  let f (x : Places n) : Index (width n) := Index.ofOrd _ (below x)
  have inj : Function.Injective f := by
    intro a b e
    have eq := congrArg Index.rank e
    simp only [f,Index.rank_ofOrd] at eq
    exact Subtype.ext (Index.rank_inj eq)
  have k := (mk_le_of_injective inj).trans_eq (mk_ord_toType _)
  simp only [Labels,mk_prod,Cardinal.lift_id]
  exact (mul_le_mul' k (mk_lt_aleph0.le.trans (widthInf n).le)).trans_eq
    (mul_eq_self (widthInf n).le)

/-- One family before choosing any subproduct. Includes the deletion
    products and multiplication by the independent Cohen order. -/
theorem fromFree (h : Arithmetic) (src : FreeInput) :
    ∃ T : ∀ n, Labels n → LevelTree (ht n), Forest T ∧
      (∀ n i, (T n i).Normal) ∧
      ∀ B : ∀ n, Set (Labels n),
      RegularIn (ℵ_ (ω+1)) (Full (Row T B)) ∧
      ∀ n i (p : Outer T B (Index Singular.K)) (D : BranchDecisions (T n i) p),
        i ∈ B n ∧ ∀ b : (T n i).Node, D.D b.height b.val p →
          i ∈ (p.1 n).supp → Compatible ((p.1 n).val i) b := by
  obtain ⟨T,g,norm⟩ := makeForest h src Labels labels
  exact ⟨T,g,norm,fun B => checked T B h g _⟩
end SingularProduct
