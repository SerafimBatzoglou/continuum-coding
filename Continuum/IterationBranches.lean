module

public import Continuum.IterationProduct
public import Continuum.IterationPrefix

/-! # The exact branch pattern at the bottom level -/

@[expose] public section
noncomputable section
namespace Continuum
open Cardinal LevelTree Set

namespace BranchDecisions
variable {ρ : Cardinal.{0}} {L : LevelTree ρ} {P : Type} [Preorder P] {p : P}

/-- At level i, decide a node of the branch and its immediate successor.
Keep a *different* successor, incompatible with every later choice. -/
def alternative_name (B : BranchDecisions L p) (split : L.Splitting) :
    AntichainDecisions ρ p L.Node := by
  let D (i : Index ρ) (w : L.Node) (r : P) := ∃ x v : L.Node,
    v.height = w.height ∧ (∀ k, i < k → w.height ≤ k) ∧ w ≤ x ∧ v ≠ w ∧
      B.D v.height v.val r ∧ ∃ s, r ≤ s ∧ B.D i x.val s
  have bad {i j : Index ρ} {w y : L.Node} {u t : P} (ij : i < j) (h : D i w u)
      (g : D j y t) (co : Compatible u t) (both : Compatible w y) : False := by
    obtain ⟨_,v,vw,next,_,ne,dv,_⟩ := h
    obtain ⟨x,_,_,_,yx,_,_,s,js,dx⟩ := g
    obtain ⟨r,ri,rj⟩ := co
    have pair : Compatible u s := ⟨r,ri,rj.trans js⟩
    have le : x ≤ v := by
      rcases (vw.le.trans (next j ij)).eq_or_lt with eq|l
      · rw [eq] at dv
        exact (Node.ext (B.unique dv dx pair)).ge
      · exact Or.inr (B.coherent l dv dx pair)
    obtain ⟨z,zi,zj⟩ := both
    exact ne (Node.same ⟨z,zj.trans (yx.trans le),zi⟩ vw)
  refine ⟨D,?_,?_⟩
  · intro i q qp
    obtain ⟨s,sq,u,d⟩ := B.dense i q qp
    let x : L.Node := ⟨u,i,B.level d⟩
    obtain ⟨a,b,ax,bx,ne,_,eq,next⟩ := split x
    obtain ⟨r,rs,z,hz⟩ := B.dense a.height s (sq.trans qp)
    let v : L.Node := ⟨z,a.height,B.level hz⟩
    by_cases e : v = a
    · refine ⟨r,rs.trans sq,b,x,v,eq,?_,bx,e ▸ ne,hz,s,rs,d⟩
      intro k hk
      exact eq.ge.trans (next k hk)
    · exact ⟨r,rs.trans sq,a,x,v,rfl,next,ax,e,hz,s,rs,d⟩
  · intro i j w y u t diff h g co both
    rcases diff.lt_or_gt with l|l
    · exact bad l h g co both
    obtain ⟨s,a,b⟩ := co
    obtain ⟨z,c,d⟩ := both
    exact bad l g h ⟨s,b,a⟩ ⟨z,d,c⟩

theorem alternatives (B : BranchDecisions L p) (split : L.Splitting) {q : P} (qp : q ≤ p) :
    ∃ (f : Index ρ → P) (y : Index ρ → L.Node), (∀ i, f i ≤ q) ∧
      ∀ i j, i ≠ j → Compatible (f i) (f j) → Incompatible (y i) (y j) := by
  let N := B.alternative_name split
  choose f le y d using fun i => N.dense i q qp
  exact ⟨f,y,le,fun i j ne => N.conflict ne (d i) (d j)⟩

end BranchDecisions

namespace Iteration.Plan

variable {P I J : Type} [Preorder P] [LinearOrder I] {L : J → LevelTree ℵ₁}
    {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J}
    {D : Plan (groundTrees P e pick)}

def selected (D : Plan (groundTrees P e pick)) (i : I) (v : Bool) : Value D.Cond :=
  if v then D.sideValue i else (D.sideValue i)ᶜ

theorem selected_iff {i : I} {p : D.Cond} (m : i ∈ p.val.supp) (v : Bool) :
    (D.selected i v).atCond p ↔ p.val.side i = v := by
  cases v
  · constructor
    · intro h
      exact Bool.eq_false_iff.mpr fun a => h p le_rfl ((D.supports m).mpr a)
    · intro h q qp hit
      have a := (D.supports (qp.2.1 m)).mp hit
      rw [(qp.2.2 _ m).1,h] at a
      contradiction
  · exact D.supports m

theorem fixed (D : Plan (groundTrees P e pick)) (p : D.Cond) (i : I) :
    ∃ q ≤ p, i ∈ q.val.supp := by
  by_cases h : i ∈ p.val.supp
  · exact ⟨p,le_rfl,h⟩
  obtain ⟨q,l,m,_⟩ := D.insert_node p i h (Labels.zero,0)
  exact ⟨q,l,m⟩

theorem no_opposite {p : D.Cond} {i : I} {v : Bool}
    (B : BranchDecisions (L (pick (i,v))) p)
    (kn : PairKnaster ℵ₁ P) (indep : Independent ℵ₀ L)
    (split : (L (pick (i,v))).Splitting) {q : D.Cond} (qp : q ≤ p) (m : i ∈ q.val.supp) :
    q.val.side i = v := by
  by_contra no
  obtain ⟨f,y,hf,bad⟩ := B.alternatives split qp
  have away (k) : (f k).val.avoids {pick (i,v)} := by
    intro j _ h
    have eq := pick.injective (show pick (j,(f k).val.side j) = pick (i,v) from h)
    have ji : j = i := congrArg Prod.fst eq
    subst j
    exact no (((hf k).2.2 i m).1.symm.trans (congrArg Prod.snd eq))
  obtain ⟨a,b,ne,⟨z,za,zb⟩,r,ra,rb,_⟩ := compatible_pair kn indep
    (finite_singleton _) f away (fun k => LevelTree.Product.single (y k))
  let t : ↥({pick (i,v)} : Set J) := ⟨_,rfl⟩
  exact bad a b ne ⟨r,ra,rb⟩ ⟨z t,za t,zb t⟩

theorem branch_selected {p : D.Cond} {i : I} {v : Bool}
    (B : BranchDecisions (L (pick (i,v))) p)
    (kn : PairKnaster ℵ₁ P) (indep : Independent ℵ₀ L)
    (split : (L (pick (i,v))).Splitting) :
    (D.selected i v).atCond p := by
  apply Value.regular
  intro q qp
  obtain ⟨r,rq,m⟩ := D.fixed q i
  exact ⟨r,rq,(selected_iff m _).mpr (no_opposite B kn indep split (rq.trans qp) m)⟩

def through (D : Plan (groundTrees P e pick)) (i : I) (v : Bool)
    (h x : Mu) (q : D.Cond) : Prop :=
  i ∈ q.val.supp ∧ q.val.side i = v ∧
    ∃ hx : x ∈ (L (pick (i,v))).level h,
      (e (pick (i,v))).node (q.val.node i) ≤ (⟨x,h,hx⟩ : (L (pick (i,v))).Node)

theorem through_down {q r : D.Cond} {i : I} {v : Bool} {h x : Mu}
    (dec : D.through i v h x q) (rq : r ≤ q) : D.through i v h x r := by
  obtain ⟨m,s,hx,l⟩ := dec
  obtain ⟨eq,node⟩ := rq.2.2 _ m
  rw [s] at node
  exact ⟨rq.2.1 m,eq.trans s,hx,le_trans node l⟩

def selectedBranch {i : I} {v : Bool} {p : D.Cond} (sel : (D.selected i v).atCond p) :
    BranchDecisions (L (pick (i,v))) p where
  D := D.through i v
  dense h q qp := by
    obtain ⟨r,rq,m⟩ := D.fixed q i
    obtain ⟨s,sr,_,n,hit⟩ := reach r m h
    have sp := (sr.trans rq).trans qp
    have side := (selected_iff hit.1 v).mp (Value.down _ sp sel)
    have l := hit.2
    rw [side] at l
    let E := e (pick (i,v))
    have ge : h ≤ (E.node (s.val.node i)).height :=
      (le_max_right _ _).trans (Node.height_le
        (show E.node (s.val.node i) ≤ E.node (h,n) from l))
    obtain ⟨y,hy,sy⟩ := (E.node (s.val.node i)).project ge
    obtain ⟨y,j,mem⟩ := y
    change j = h at hy
    subst j
    exact ⟨s,sr.trans rq,y,hit.1,side,mem,sy⟩
  level dec := dec.2.2.choose
  unique {h x y q r} dx dy co := by
    obtain ⟨s,sq,sr⟩ := co
    obtain ⟨_,_,hx,l⟩ := through_down dx sq
    obtain ⟨_,_,hy,k⟩ := through_down dy sr
    exact congrArg Node.val (Node.same ⟨_,l,k⟩ rfl)
  coherent {h j x y q r} lt dx dy co := by
    obtain ⟨s,sq,sr⟩ := co
    obtain ⟨_,_,hx,l⟩ := through_down dx sq
    obtain ⟨_,_,hy,k⟩ := through_down dy sr
    exact Node.pred_of_lt ⟨_,l,k⟩ lt

/-- For every condition, including ones omitting i, a branch can be named
on its whole cone exactly when that cone forces selection of this side. -/
theorem branch_iff (kn : PairKnaster ℵ₁ P) (indep : Independent ℵ₀ L)
    (split : ∀ j, (L j).Splitting) (p : D.Cond) (i : I) (v : Bool) :
    Nonempty (BranchDecisions (L (pick (i,v))) p) ↔ (D.selected i v).atCond p :=
  ⟨fun ⟨B⟩ => branch_selected B kn indep (split _),fun h => ⟨selectedBranch h⟩⟩

end Iteration.Plan
end Continuum
end
