import OmegaAD.ConeOrder

/-! Preservation by the product test, including the branch clause.
Maximal antichains remove the need to recursively choose increasing heights. -/
noncomputable section
namespace OmegaAD.Tree.Roots
open Continuum Value Forcing Pattern Cardinal Set
variable {T : I → Ground} (D : Roots T)
    {P : Type} [Preorder P]

theorem finds_true (cc : ChainCondition ℵ₁ (P × D.Cond)) : D.Finds P true := by
  intro p A d leg h
  let S : Set (P × D.Cond) := {z | z.1 ≤ p ∧ A z.2.level z.2.tuple z.1}
  obtain ⟨t,sub,anti,pred⟩ := antichain S
  obtain ⟨b,hb⟩ := smallBound (cc.thin anti) (fun x => x.val.2.level)
  obtain ⟨q,k,a,l,y,u⟩ := h p le_rfl b
  let z : D.Cond := ⟨a,y,leg _ _ _ u⟩
  obtain ⟨w,m,r,i,j⟩ := pred (q,z) ⟨k,u⟩
  have ord := (hb ⟨w,m⟩).trans l
  have e := D.edge_of_compatible (u := w.2) (v := z) ⟨r.2,j.2,i.2⟩ ord
  exact ⟨r.1,i.1.trans k,_,_,ord,_,_,d j.1 (sub m).2,d i.1 u,iff_of_true e rfl⟩

theorem finds_false (cc : ChainCondition ℵ₁ (P × D.Cond)) : D.Finds P false := by
  intro p A d leg h
  by_contra no
  have lin (q : P) (l : q ≤ p) {a b x y} (u : A a x q) (v : A b y q) (ab : a < b) :
      D.edge a x b y :=
    of_not_not fun g => no ⟨q,l,a,b,ab,x,y,u,v,iff_of_false g Bool.false_ne_true⟩
  let B (c : I) (z : D.Tuple) (q : P) :=
    D.nodes c z ∧ ∃ a x b y, c = inc a ∧ A a x q ∧ A b y q ∧ c < b ∧
       D.edge a x c z ∧ ¬D.edge c z b y
  have down : Persistent B := by
    rintro c z q r l ⟨u,a,x,b,y,e,v,w,t,i,j⟩
    exact ⟨u,a,x,b,y,e,d l v,d l w,t,i,j⟩
  have high : High B p := by
    intro q l i
    obtain ⟨r,k,a,ia,x,m⟩ := h q l i
    obtain ⟨s,g,b,ab,y,n⟩ := h r (k.trans l) (inc a)
    obtain ⟨z,u,e,t⟩ := D.side (leg _ _ _ m) (leg _ _ _ n) ab
    exact ⟨s,g.trans k,_,ia.trans (inc_higher _),z,u,a,x,b,y,rfl,d g m,n,ab,e,t⟩
  obtain ⟨q,k,c,b,cb,z,w,⟨_,_,_,i,v,_,_,hi,ci,_,bad⟩,
    ⟨_,a,x,_,_,rfl,hx,_,_,xw,_⟩,e⟩ :=
    D.finds_true cc p B down (fun _ _ _ u => u.1) high
  obtain ⟨r,l,j,t,y,hy⟩ := h q k (max a i)
  have g := lin r (l.trans k) (d l hi) hy (max_lt_iff.mp t).2
  have f := lin r (l.trans k) (d l hx) hy (max_lt_iff.mp t).1
  have m : D.edge c z j y := by
    rcases (Pattern.below_inc.mp cb).eq_or_lt with h'|h'
    · cases h'
      rw [D.unique (e.mpr rfl) xw]
      exact f
    · exact D.trans (D.precedes (e.mpr rfl) xw h') f
  exact bad (D.precedes m g ci)

def Preserves (e : Table) (T : I → Ground) (P : Type) [Preorder P] : Prop :=
  ∀ D : Roots T, source e D.support → ChainCondition ℵ₁ (P × D.Cond)

theorem Preserves.protectedTrees {e : Table} (h : Preserves e T P) : Protected e T P := by
  intro D s pol
  cases pol
  · exact D.finds_false (h D s)
  · exact D.finds_true (h D s)

end OmegaAD.Tree.Roots
