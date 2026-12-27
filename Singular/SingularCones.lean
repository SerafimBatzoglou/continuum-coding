import SingularProtection
import Continuum.IterationBranches
namespace SingularProduct
open Continuum Cardinal Set LevelTree
variable {θ ρ : Cardinal.{0}} {I : Type} {T : I → LevelTree ρ} {B : Set I}

/-- A single sibling pair is repeated. All other indices are distinct. -/
def Twin (θ : Cardinal.{0}) {ρ : Cardinal.{0}} {I : Type}
    (T : I → LevelTree ρ) (i : I) : Prop :=
  ∀ u : Set I, #u < θ → i ∈ u → ∀ a b : (T i).Node, Incompatible a b →
    LocalPair ρ (fun (x : Slice T u) (y : (T i).Node) =>
      (∀ h : i ∈ u, x ⟨i,h⟩ ≤ a) ∧ y ≤ b)

def InsidePair {i : I} (a b : (T i).Node)
    (p : Product θ T B) (y : (T i).Node) :=
  i ∈ p.supp ∧ p.val i ≤ a ∧ y ≤ b

theorem conePair (inf : ℵ₀ ≤ θ) (eq : Order.succ θ = ρ) (size : #I ≤ θ)
    (few : Delta.FewRoots θ I) {i : I} (tw : Twin θ T i)
    {a b : (T i).Node} (inc : Incompatible a b) :
    LocalPair ρ (InsidePair (B := B) (θ := θ) a b) := by
  intro J large f g ok
  let code (j : J) : Delta.Roots θ (univ : Set I) := ⟨(f j).supp,subset_univ _,(f j).small⟩
  have big : θ < #(univ : Set J) := by
    rw [mk_univ]
    exact Order.succ_le_iff.mp (eq.le.trans large)
  obtain ⟨t,_,sz,same⟩ := Delta.thin inf univ big code (few _ (by rwa [mk_univ]))
  obtain ⟨j⟩ := mk_ne_zero_iff.mp ((aleph0_pos.trans_le inf).trans sz).ne'
  let u := (f j.val).supp
  have sameU (k : t) : (f k.val).supp = u :=
    congrArg Subtype.val (same _ k.property _ j.property)
  let x (k : t) : Slice T u := fun l => (f k.val).val l.val
  obtain ⟨k,l,ne,⟨z,c,d⟩,pair⟩ :=
    tw u (f j.val).small (ok j.val).1 a b inc (eq.ge.trans (Order.succ_le_iff.mpr sz))
      x (fun k => g k.val) (fun k => ⟨fun _ => (ok k.val).2.1,(ok k.val).2.2⟩)
  refine ⟨k.val,l.val,fun e => ne (Subtype.ext e),Product.compatible inf ?_,pair⟩
  intro m hm
  let w : u := ⟨m,(sameU k) ▸ hm.1⟩
  exact ⟨z w,c w,d w⟩

theorem aboveEmbedding (reg : RegularHeight ρ) (v : Index ρ) :
    ∃ f : Index ρ ↪ Index ρ, ∀ i, v < f i := by
  let _ := reg.no_max
  have co : IsCofinal (Ioi v) := by
    intro x
    obtain ⟨y,h⟩ := exists_gt (max x v)
    exact ⟨y,(le_max_right _ _).trans_lt h,(le_max_left _ _).trans h.le⟩
  have le : #(Index ρ) ≤ #(Ioi v) := (mk_ord_toType _).le.trans
    (reg.cof_eq.ge.trans (Order.cof_le co))
  obtain ⟨e⟩ := (le_def _ _).mp le
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

variable {F : ℕ → Type} [∀ n, Preorder (F n)] {n : ℕ} {C : Type} [Preorder C]
    {L : LevelTree ρ} {p : Full F × C}

theorem forbidCone (reg : RegularHeight ρ) (inf : ℵ₀ ≤ θ) (eq : Order.succ θ = ρ)
    (size : ∀ j < n, #(F j) ≤ θ) (cl : ∀ j > n, Through ρ (F j))
    (kn : PairKnaster ρ C) (split : L.Splitting) (D : BranchDecisions L p)
    (b : L.Node) (dec : D.D b.height b.val p)
    {G : F n → L.Node → Prop} (cc : LocalPair ρ G)
    (ok : ∀ r ≤ p, ∀ y ≤ b, G (r.1 n) y) : False := by
  obtain ⟨f,hf⟩ := aboveEmbedding reg b.height
  let A := D.alternative_name split
  let H : AntichainDecisions ρ p L.Node :=
    ⟨fun i => A.D (f i),fun i => A.dense (f i),
      fun ne => A.conflict (f.injective.ne ne)⟩
  apply protect inf eq size cl kn H cc
  intro i q qp
  obtain ⟨r,l,y,hy⟩ := H.dense i q qp
  refine ⟨r,l,y,hy,ok _ (l.trans qp) y ?_⟩
  change (∃ x v : L.Node, v.height = y.height ∧ (∀ k, f i < k → y.height ≤ k) ∧
    y ≤ x ∧ v ≠ y ∧ D.D v.height v.val r ∧ ∃ s, r ≤ s ∧ D.D (f i) x.val s) at hy
  obtain ⟨x,_,_,_,yx,_,_,s,rs,dx⟩ := hy
  exact yx.trans (Or.inr (D.coherent (hf i) dec dx ⟨r,l.trans qp,rs⟩))

theorem forbidMissing (inf : ℵ₀ ≤ θ) (eq : Order.succ θ = ρ)
    (size : ∀ j < n, #(F j) ≤ θ) (cl : ∀ j > n, Through ρ (F j))
    (kn : PairKnaster ρ C) (split : L.Splitting) (D : BranchDecisions L p)
    (cc : ChainCondition ρ (F n × L.Node)) : False := by
  have lp : LocalPair ρ (fun (_ : F n) (_ : L.Node) => True) := by
    intro J large a b _
    obtain ⟨i,j,d,z,l,k⟩ := cc.many (fun i => (a i,b i)) large
    exact ⟨i,j,d,⟨z.1,l.1,k.1⟩,z.2,l.2,k.2⟩
  let A := D.alternative_name split
  apply protect (G := fun (_ : F n) (_ : L.Node) => True) inf eq size cl kn A @lp
  intro i q qp
  obtain ⟨r,l,y,h⟩ := A.dense i q qp
  exact ⟨r,l,y,h,trivial⟩
end SingularProduct
