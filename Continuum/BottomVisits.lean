import Continuum.SpareProducts

/-! # The cofinal branch in a selected named bottom tree -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points mono strict)
open FiniteHeight.Tower (inf regular)
open Iteration.Prescribe (compose)
variable {P R E : Type} [Preorder P] [Preorder R] {m : ℕ}
open Iteration (Label Point NumberedName TreeInput firstLevel height BijectionAt)
open Stem
variable {G : Arithmetic (base 0) (base 1)} {N : Stem (base 1) → Value P}
    {π : Projection R P} {x y : Point} {s t : Stem (base 1)} {p : P}
open Iteration.Prescribe (LabelsAt FinitePart Combined extension_min extension_refl)
namespace Bottom
variable {I J V X : Type} {L : LabelsAt P V} {Z : J → Stem (base 1) → Value P}
    {pick : I × Bool ↪ J}
open Iteration (Raw Plan)
variable {t : TreesAt G Z}
variable [LinearOrder I] {D : Plan (trees t L X pick)}
variable {i : I} {b : Bool} {a c : D.Cond}

theorem supported (m : i ∈ a.val.supp) :
    (lit (D.sideValue i) b).atCond a ↔ a.val.side i = b := by
  cases b
  · constructor
    · intro h
      exact Bool.eq_false_iff.mpr fun d => h _ le_rfl ((D.supports m).mpr d)
    · intro e c l v
      have same := (l.2.2 _ m).1
      exact Bool.false_ne_true (e.symm.trans (same.symm.trans ((D.supports (l.2.1 m)).mp v)))
  · exact D.supports m

def Visit (i : I) (b : Bool) (s : Stem (base 1)) (a : D.Cond) :=
  i ∈ a.val.supp ∧ a.val.side i = b ∧
    ∃ y v, ((trees t L X pick i b).rel (a.val.node i) y).atCond a.val.base ∧
      Marks (t.displayed (pick (i,b))) y v ((start D).proj a) ∧ v ≤ s

theorem Visit.down (m : Visit i b s a) (l : c ≤ a) : Visit i b s c := by
  obtain ⟨h,e,y,v,r,n,u⟩ := m
  obtain ⟨eq,d⟩ := l.2.2 _ h
  rw [e] at d
  exact ⟨l.2.1 h,eq.trans e,y,v,(trees t L X pick i b).trans d (Value.down _ l.1 r),
    n.down ((start D).mono l),u⟩

theorem Visit.valid (m : Visit i b s a) : (pullTrees (start D) Z (pick (i,b)) s).atCond a := by
  obtain ⟨_,_,_,_,_,n,u⟩ := m
  exact (t.displayed _).down u _ n.valid.1

theorem Visit.fit {r : Stem (base 1)} (m : Visit i b s a) (n : Visit i b r a) :
    Compatible s r := by
  obtain ⟨_,_,y,v,e,h,l⟩ := m
  obtain ⟨_,_,z,w,f,g,k⟩ := n
  obtain ⟨p,d,u,q⟩ := decide (t.displayed (pick (i,b))) (a.val.node i) ((start D).proj a)
  exact ⟨u,((q.compare (h.down d)).mp (Value.down _ d e)).trans l,
    ((q.compare (g.down d)).mp (Value.down _ d f)).trans k⟩

theorem visit (m : (lit (D.sideValue i) b).atCond a) (j : Label) :
    ∃ c ≤ a, ∃ s, Visit i b s c ∧ s.ht = j := by
  have ex : ∃ r ≤ a, i ∈ r.val.supp := by
    by_cases d : i ∈ a.val.supp
    · exact ⟨a,le_rfl,d⟩
    obtain ⟨r,l,h,_⟩ := D.insert_node a i d (firstLevel,0)
    exact ⟨r,l,h⟩
  obtain ⟨r,l,h⟩ := ex
  let γ := FiniteHeight.Tower.Syntax.mu j
  have high : j ≤ height γ := by
    apply le_of_not_gt
    intro lt
    rw [← Index.rank_lt_rank,height,Packing.lift_eq] at lt
    have eq : Index.rank γ = Index.rank j := Packing.lift_eq FiniteHeight.Tower.Syntax.first_eq.le j
    exact (le_max_right _ γ).not_gt (Index.rank_lt_rank.mp (lt.trans_eq eq.symm))
  obtain ⟨u,d,_,n,k,f⟩ := Iteration.Plan.reach r h γ
  have e := (supported k).mp (Value.down _ (d.trans l) m)
  rw [e] at f
  obtain ⟨p,w,s,v⟩ := decide (t.displayed (pick (i,b))) (γ,n) ((start D).proj u)
  obtain ⟨c,c₁,c₂⟩ := (start D).lift _ _ w
  obtain ⟨eq,t'⟩ := c₁.2.2 _ k
  rw [e] at t'
  exact ⟨c,c₁.trans (d.trans l),cut s.bits j,⟨c₁.2.1 k,eq.trans e,(γ,n),s,
    (trees t L X pick i b).trans t' (Value.down _ c₁.1 f),v.down c₂,
    high.trans_eq v.valid.2.symm,rfl⟩,rfl⟩



def path (m : (lit (D.sideValue i) b).atCond a) :
    Through (relation G (pullTrees (start D) Z (pick (i,b)))) a where
  D j x q := q ≤ a ∧ ∃ s, Visit i b s q ∧ s.ht = j ∧ G.code s = x
  below h := h.1
  dense j q l := by
    obtain ⟨r,d,s,k,e⟩ := visit (D := D) (Value.down _ l m) j
    exact ⟨r,d,_,d.trans l,s,k,e,rfl⟩
  level := by
    rintro _ _ _ ⟨_,s,k,rfl,rfl⟩
    exact (level_at G).mpr ⟨s,k.valid,rfl,rfl⟩
  unique := by
    rintro _ _ _ _ _ ⟨_,s,h,rfl,rfl⟩ ⟨_,v,g,e,rfl⟩ ⟨z,l,k⟩
    exact congrArg G.code (same ((h.down l).fit (g.down k)) e.symm)
  coherent := by
    rintro _ _ _ _ _ _ lt ⟨_,s,h,rfl,rfl⟩ ⟨_,v,g,rfl,rfl⟩ z l k
    have u := h.down l
    have w := g.down k
    obtain ⟨_,e,f⟩ := u.fit w
    exact (pred_at G).mpr ⟨s,v,u.valid,w.valid,rfl,rfl,lt,e.2.compare f.2 lt.le⟩

theorem exact (cl : ShortClosed (base 1) P) (D : Plan (trees t L X pick)) (i : I) (b : Bool) :
    pathValue (relation G (pullTrees (start D) Z (pick (i,b)))) = lit (D.sideValue i) b := by
  apply Value.ext
  intro p
  constructor
  · intro m
    apply Value.regular
    intro q l
    obtain ⟨r,d,⟨v⟩⟩ := m q l
    by_contra! bad
    have no : ∀ s ≤ r, avoids s.val {pick (i,b)} := by
      intro s k j h e
      obtain ⟨rfl,g⟩ := Prod.mk.inj (pick.injective (show pick (j,s.val.side j) = pick (i,b) from e))
      exact bad s (k.trans d) ((supported h).mpr g)
    exact no_path ((t.displayed _).lift (start D)) (spare cl _ no) v
  · exact fun m q l => ⟨q,le_rfl,⟨path (D := D) (Value.down _ l m)⟩⟩

end Bottom
end Continuum.Preparation
end
