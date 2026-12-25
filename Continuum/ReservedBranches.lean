import Continuum.GroundPacking
import Continuum.IterationBranches

/-! # Exact branch values over the joint forcing -/

noncomputable section
namespace Continuum.Iteration.Prescribe
open Cardinal Set Value SmallName BooleanTest Test Preparation Exclusion Tags LevelTree

variable {B : Set Mu} {X I J : Type} [LinearOrder I] {L : J → LevelTree ℵ₁}
    {e : ∀ j, Numbered (L j)} {pick : I × Bool ↪ J} {u : Set J}
    {D : Plan (groundTrees (WithCohen B X) e pick)}

theorem reserved {p : D.Cond} {i : I} {v : Bool}
    (d : BranchDecisions (L (pick (i,v))) p) (indep : Independent ℵ₀ L)
    (split : (L (pick (i,v))).Splitting) : (D.selected i v).atCond p := by
  apply Value.regular
  intro t tp
  obtain ⟨q,qt,m⟩ := D.fixed t i
  refine ⟨q,qt,(Plan.selected_iff m v).mpr ?_⟩
  by_contra no
  let j := pick (i,v)
  let a : D.Segment univ := ⟨q,subset_univ _⟩
  have away (w : D.Segment univ) (wa : w ≤ a) : w.val.val.avoids {j} := by
    intro k _ h
    have eq := pick.injective (show pick (k,w.val.val.side k) = pick (i,v) from h)
    have ki : k = i := congrArg Prod.fst eq
    subst k
    exact no (((wa.2.2 i m).1.symm.trans (congrArg Prod.snd eq)))
  let r : Plan.Below a := ⟨a,le_rfl⟩
  let N := d.alternative_name split
  apply no_decisions (p := r) (unused_products a indep (finite_singleton j) away)
  let G (h : Mu) (x : Slice L {j}) (s : Plan.Below a) :=
    ∃ y, x = LevelTree.Product.single (T := L) (i := j) y ∧ N.D h y s.val.val
  refine ⟨G,?_,?_⟩
  · intro h s _
    have sq : s.val.val ≤ q := s.property
    obtain ⟨w,ws,y,hy⟩ := N.dense h _ (sq.trans (qt.trans tp))
    exact ⟨⟨⟨w,subset_univ _⟩,ws.trans sq⟩,ws,_,y,rfl,hy⟩
  · rintro h k _ _ s w ne ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩ ⟨z,l,g⟩ ⟨b,bx,by'⟩
    let c : ↥({j} : Set J) := ⟨_,rfl⟩
    exact N.conflict ne hx hy ⟨z.val.val,l,g⟩ ⟨b c,bx c,by' c⟩

theorem exact_branch (indep : Independent ℵ₀ L) (split : ∀ j, (L j).Splitting)
    (p : D.Cond) (i : I) (v : Bool) :
    Nonempty (BranchDecisions (L (pick (i,v))) p) ↔ (D.selected i v).atCond p :=
  ⟨fun ⟨d⟩ => reserved d indep (split _),fun h => ⟨Plan.selectedBranch h⟩⟩

end Continuum.Iteration.Prescribe
end
