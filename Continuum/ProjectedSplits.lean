import Continuum.ProjectedBranch

/-! # Intervals of divergence below decisions on a projected branch -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

namespace BranchLift
open Stem

variable {r : R} (b : Through (lifted π (relation A N)) r)

theorem node (j : Points i) {x : R} (l : x ≤ r) :
    ∃ y ≤ x, ∃ s : Stem (base i), s.ht = j ∧ b.D s.ht (A.code s) y := by
  obtain ⟨y,d,v,m⟩ := b.dense j x l
  obtain ⟨s,_,rfl,rfl⟩ := (level_at A (N := N) (p := π.proj y)).mp (b.level m)
  exact ⟨y,d,s,rfl,m⟩

theorem extends_node {s t : Stem (base i)} {x y : R}
    (a : b.D s.ht (A.code s) x) (d : b.D t.ht (A.code t) y)
    (c : Compatible x y) (l : s.ht ≤ t.ht) : t ≤ s := by
  rcases l.eq_or_lt with e|e
  · rw [e] at a
    exact (A.code.injective (b.unique a d c)).ge
  obtain ⟨z,u,v⟩ := c
  obtain ⟨_,_,_,_,eq,f,_,h⟩ := (pred_at A (N := N) (p := π.proj z)).mp (b.coherent e a d z u v)
  obtain rfl := A.code.injective eq
  obtain rfl := A.code.injective f
  exact h

def Diverge (d : Points i × Points i) (s t : Stem (base i)) :=
  ∃ u v w : Stem (base i), u.ht = d.1 ∧ v.ht = d.2 ∧ w.ht = d.2 ∧
    v ≤ u ∧ w ≤ u ∧ v ≠ w ∧ s ≤ v ∧ t ≤ w

theorem incompatible_intervals {d e : Points i × Points i} {s t : Stem (base i)}
    (l : d.2 < e.1) (h : Diverge d s t) (g : Diverge e s t) : False := by
  obtain ⟨u,v,w,_,a,c,_,_,n,x,y⟩ := h
  obtain ⟨b,v',w',k,_,_,v'b,w'b,_,j,o⟩ := g
  have vb := x.2.compare (j.trans v'b).2 (a.le.trans (l.le.trans k.ge))
  have wb := y.2.compare (o.trans w'b).2 (c.le.trans (l.le.trans k.ge))
  exact n (same ⟨b,vb,wb⟩ (a.trans c.symm))

def Witness (d : Points i × Points i) (p : P) :=
  d.1 < d.2 ∧ ∃ x y s t, p ≤ π.proj x ∧ p ≤ π.proj y ∧
    b.D s.ht (A.code s) x ∧ b.D t.ht (A.code t) y ∧ s.ht = d.2 ∧ t.ht = d.2 ∧
    Diverge d s t

theorem find_split (no : ∀ q ≤ π.proj r, ¬ Nonempty (Through (relation A N) q))
    (l : p ≤ π.proj r) (j : Points i) :
    ∃ q ≤ p, ∃ k, Witness b (j,k) q := by
  obtain ⟨x,u,v⟩ := π.lift r p l
  obtain ⟨z,c,s,hs,a⟩ := node b j u
  have e := (π.mono c).trans v
  obtain ⟨k,f,g,y,w,zy,zw,m,n,⟨q,qy,qw⟩,ne⟩ :=
    split b (c.trans u) (no _ (e.trans l))
  obtain ⟨t,_,ht,rfl⟩ := (level_at A (N := N) (p := π.proj y)).mp (b.level m)
  obtain ⟨o,_,ho,rfl⟩ := (level_at A (N := N) (p := π.proj w)).mp (b.level n)
  rw [← ht] at m
  rw [← ho] at n
  have lt : j < k := by
    by_contra! ge
    have st := extends_node b m a ⟨_,le_rfl,zy⟩ (ht.le.trans (ge.trans hs.ge))
    have so := extends_node b n a ⟨_,le_rfl,zw⟩ (ho.le.trans (ge.trans hs.ge))
    exact ne (congrArg A.code (same ⟨s,st,so⟩ (ht.trans ho.symm)))
  have ts := extends_node b a m ⟨_,zy,le_rfl⟩ (hs.le.trans (lt.le.trans ht.ge))
  have os := extends_node b a n ⟨_,zw,le_rfl⟩ (hs.le.trans (lt.le.trans ho.ge))
  exact ⟨q,qy.trans ((π.mono zy).trans e),k,lt,y,w,t,o,qy,qw,m,n,ht,ho,
    s,t,o,hs,ht,ho,ts,os,fun h => ne (congrArg A.code h),le_rfl,le_rfl⟩

end BranchLift

end Continuum.Preparation
end
