module

public import Continuum.NumberedTree
public import Continuum.TreeProduct
public import Continuum.IterationExact

/-! # The combined order preserves finite products on unused tree indices

Use the independent product once, retaining a separate finite Cohen
condition for the selected sides. This handles successors and limits
together, including products containing the opposite sides of old pairs.
-/

@[expose] public section
noncomputable section
namespace Continuum.Iteration
open Cardinal LevelTree Set

variable {P I J : Type} [Preorder P] {L : J → LevelTree ℵ₁}

def groundTrees (P : Type) [Preorder P] (e : ∀ j, Numbered (L j))
    (pick : I × Bool ↪ J) : Trees P I :=
  fun i v => (e (pick (i,v))).ground P

variable {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J}
    {u : Set J}

namespace Raw

def chosen (a : Raw (groundTrees P e pick)) (i : I) : J := pick (i,a.side i)

theorem chosen_inj (a : Raw (groundTrees P e pick)) : Function.Injective a.chosen :=
  fun _ _ h => congrArg Prod.fst (pick.injective h)

def avoids (a : Raw (groundTrees P e pick)) (u : Set J) : Prop :=
  ∀ i ∈ a.supp, a.chosen i ∉ u

open Classical in
def bits (a : Raw (groundTrees P e pick)) : Cohen I Bool where
  val i := if i ∈ a.supp then some (a.side i) else none
  fin := a.fin.subset (fun i hi => by simpa using hi)

theorem agree {a b : Raw (groundTrees P e pick)} (co : Compatible a.bits b.bits)
    (i : I) (ha : i ∈ a.supp) (hb : i ∈ b.supp) : a.side i = b.side i := by
  obtain ⟨w,x,y⟩ := co
  have eq := (x i (by simp [Cohen.supp,bits,ha])).symm.trans
    (y i (by simp [Cohen.supp,bits,hb]))
  simpa [bits,ha,hb] using eq

abbrev Full (L : J → LevelTree ℵ₁) := LevelTree.Product ℵ₀ L univ

theorem pack (a : Raw (groundTrees P e pick)) (away : a.avoids u)
    (small : u.Finite) (z : Slice L u) :
    ∃ y : Full L,
      (∀ i ∈ a.supp, a.chosen i ∈ y.supp ∧
        y.val (a.chosen i) = (e (a.chosen i)).node (a.node i)) ∧
      ∀ k : u, k.val ∈ y.supp ∧ y.val k.val = z k := by
  classical
  let f := Function.extend a.chosen a.node (fun _ => (Labels.zero,0))
  let g (j : J) : (L j).Node := if h : j ∈ u then z ⟨j,h⟩ else (e j).node (f j)
  let b := a.chosen '' a.supp ∪ u
  have fin : b.Finite := (a.fin.image _).union small
  refine ⟨⟨b,subset_univ _,lt_aleph0_iff_set_finite.mpr fin,g⟩,?_,?_⟩
  · intro i hi
    refine ⟨Or.inl (mem_image_of_mem _ hi),?_⟩
    exact (dite_eq_right (away _ hi)).trans (congrArg (e _).node
      (a.chosen_inj.extend_apply a.node (fun _ => (Labels.zero,0)) i))
  · intro k
    exact ⟨Or.inr k.property,dite_eq_left k.property⟩

/-- At a common coordinate first check the side, then the node in
that tree. The lower bound uses precisely the union of supports. -/
theorem amalgamate {a b : Raw (groundTrees P e pick)} (co : Compatible a.base b.base)
    (bits : Compatible a.bits b.bits)
    (nodes : ∀ i ∈ a.supp ∩ b.supp, ∃ x,
      (e (a.chosen i)).node x ≤ (e (a.chosen i)).node (a.node i) ∧
      (e (b.chosen i)).node x ≤ (e (b.chosen i)).node (b.node i)) :
    Compatible a b := by
  classical
  obtain ⟨r,ra,rb⟩ := co
  have ex (i : I) : ∃ x,
      (i ∈ a.supp → (e (a.chosen i)).node x ≤ (e (a.chosen i)).node (a.node i)) ∧
      (i ∈ b.supp → (e (b.chosen i)).node x ≤ (e (b.chosen i)).node (b.node i)) := by
    by_cases ha : i ∈ a.supp
    · by_cases hb : i ∈ b.supp
      · obtain ⟨x,l,k⟩ := nodes i ⟨ha,hb⟩
        exact ⟨x,fun _ => l,fun _ => k⟩
      · exact ⟨a.node i,fun _ => le_rfl,fun h => (hb h).elim⟩
    · exact ⟨b.node i,fun h => (ha h).elim,fun _ => le_rfl⟩
  choose f l k using ex
  let w : Raw (groundTrees P e pick) :=
    ⟨r,_,a.fin.union b.fin,fun i => if i ∈ a.supp then a.side i else b.side i,f⟩
  refine ⟨w,⟨ra,subset_union_left,fun i hi => ⟨ite_eq_left hi,l _ hi⟩⟩,
    rb,subset_union_right,fun i hi => ⟨?_,k _ hi⟩⟩
  by_cases h : i ∈ a.supp
  · exact (ite_eq_left h).trans (agree bits i h hi)
  · exact ite_eq_right h

end Raw
namespace Plan
variable [LinearOrder I] {D : Plan (groundTrees P e pick)}

/-- For any family avoiding u, find two members with compatible u-parts
and a common legal extension supported on the union. -/
theorem compatible_pair (kn : PairKnaster ℵ₁ P) (indep : Independent ℵ₀ L)
    (small : u.Finite) (f : Mu → D.Cond) (away : ∀ i, (f i).val.avoids u)
    (z : Mu → Slice L u) :
    ∃ i j, i ≠ j ∧ Compatible (z i) (z j) ∧
      ∃ r : D.Cond, r ≤ f i ∧ r ≤ f j ∧ r.val.supp ⊆ (f i).val.supp ∪ (f j).val.supp := by
  choose y used extra using fun i => (f i).val.pack (away i) small (z i)
  have cc : ChainCondition ℵ₁ ((P × Cohen I Bool) × Raw.Full L) :=
    PairKnaster.product_cc (kn.prod Cohen.pairKnaster)
      (LevelTree.Product.cc isRegular_aleph0 Delta.finite_roots succ_aleph0 indep)
  obtain ⟨i,j,ne,⟨⟨p,c⟩,w⟩,⟨⟨pi',ci⟩,wi⟩,⟨⟨pj,cj⟩,wj⟩⟩ :=
    cc (fun i => (((f i).val.base,(f i).val.bits),y i))
  have co : Compatible (z i) (z j) := by
    refine ⟨fun k => w.val k.val,fun k => ?_,fun k => ?_⟩
    · exact (wi.2 _ (extra i k).1).trans_eq (extra i k).2
    · exact (wj.2 _ (extra j k).1).trans_eq (extra j k).2
  have bits : Compatible (f i).val.bits (f j).val.bits := ⟨c,ci,cj⟩
  have raw : Compatible (f i).val (f j).val := by
    apply Raw.amalgamate ⟨p,pi',pj⟩ bits
    intro k hk
    have eq : (f j).val.chosen k = (f i).val.chosen k := by
      unfold Raw.chosen
      rw [Raw.agree bits k hk.1 hk.2]
    have a := (wi.2 _ (used i k hk.1).1).trans_eq (used i k hk.1).2
    have b := (wj.2 _ (used j k hk.2).1).trans_eq (used j k hk.2).2
    rw [eq] at b ⊢
    obtain ⟨x,hx⟩ := (e _).cofinal (w.val ((f i).val.chosen k))
    exact ⟨x,hx.trans a,hx.trans b⟩
  obtain ⟨r,l,k,ok,sub⟩ := (f i).property.joint (f j).property raw
  exact ⟨i,j,ne,co,⟨r,ok⟩,l,k,sub⟩

theorem combined_ccc (D : Plan (groundTrees P e pick))
    (kn : PairKnaster ℵ₁ P) (indep : Independent ℵ₀ L) : CCC D.Cond := by
  apply ChainCondition.ccc_iff.mp
  intro f
  let z : Slice L ∅ := fun j => (notMem_empty j.val j.property).elim
  obtain ⟨i,j,ne,_,r,l,k,_⟩ := compatible_pair kn indep finite_empty f
    (fun _ _ _ => notMem_empty _) (fun _ => z)
  exact ⟨i,j,ne,r,l,k⟩

abbrev Segment (D : Plan (groundTrees P e pick)) (A : Set I) :=
  {q : D.Cond // q.val.supp ⊆ A}

abbrev Below {A : Set I} (p : D.Segment A) := {q : D.Segment A // q ≤ p}

/-- This is local below any condition of any prefix, including a limit
prefix. An index is unused when no extension has selected that index. -/
theorem product_cc {A : Set I} (p : D.Segment A) (kn : PairKnaster ℵ₁ P)
    (indep : Independent ℵ₀ L) (small : u.Finite)
    (unused : ∀ q : D.Segment A, q ≤ p → q.val.val.avoids u) :
    ChainCondition ℵ₁ (Below p × Slice L u) := by
  intro f
  obtain ⟨i,j,ne,⟨z,l,k⟩,r,ri,rj,sub⟩ := compatible_pair kn indep small
    (fun i => (f i).1.val.val) (fun i => unused _ (f i).1.property) (fun i => (f i).2)
  have dom := sub.trans (union_subset (f i).1.val.property (f j).1.val.property)
  have le : (⟨r,dom⟩ : D.Segment A) ≤ (f i).1.val := ri
  exact ⟨i,j,ne,(⟨⟨r,dom⟩,le.trans (f i).1.property⟩,z),⟨ri,l⟩,⟨rj,k⟩⟩

theorem preserves {A : Set I} (p : D.Segment A) (kn : PairKnaster ℵ₁ P)
    (indep : Independent ℵ₀ L) (small : u.Finite)
    (unused : ∀ q : D.Segment A, q ≤ p → q.val.val.avoids u)
    {q : Below p} (bad : AntichainDecisions ℵ₁ q (Slice L u)) : False :=
  bad.product (product_cc p kn indep small unused)

theorem segment_ccc (D : Plan (groundTrees P e pick)) (A : Set I)
    (kn : PairKnaster ℵ₁ P) (indep : Independent ℵ₀ L) : CCC (D.Segment A) := by
  apply ChainCondition.ccc_iff.mp
  intro f
  let z : Slice L ∅ := fun j => (notMem_empty j.val j.property).elim
  obtain ⟨i,j,ne,_,r,l,k,s⟩ := compatible_pair kn indep finite_empty (fun i => (f i).val)
    (fun _ _ _ => notMem_empty _) (fun _ => z)
  exact ⟨i,j,ne,⟨r,s.trans (union_subset (f i).property (f j).property)⟩,l,k⟩

open BooleanTest Exclusion

theorem independent_exact [WellFoundedLT I] {B : Set Mu} {X : Type}
    {z : B × Kappa → Mu → Mu} (D : Plan (groundTrees (Base z X) e pick))
    (indep : Independent ℵ₀ L) (ch : (2 ^ ℵ₀ : Cardinal.{0}) = ℵ₁)
    (inj : Function.Injective z) (missing : ∀ i ∉ B, Supplies i (tag B) z) :
    {i | ∃ x : Kappa → Real D.Cond, Witness i x} = B :=
  D.exact_tags (D.combined_ccc (Q.pairKnaster.prod Cohen.pairKnaster) indep) ch inj missing

end Plan

end Continuum.Iteration
end
