import Continuum.TreeRealization
import Continuum.GenericLevels

/-! # Roots and nodes at limit levels in both tree constructions -/

namespace Continuum
open Cardinal Set
variable {θ ρ : Cardinal.{0}} {h : Index ρ}

/-- This includes the bottom level, where there are no predecessors. -/
def LimitLevel (h : Index ρ) := ∀ i < h, ∃ j, i < j ∧ j < h

namespace Sealing
open Stem

theorem Stem.limit_ext {x y : Stem ρ} (lim : LimitLevel h) (a : x.ht = h) (b : y.ht = h)
    (agree : ∀ j < h, y ≤ cut x.bits j) : x = y := by
  apply Stem.ext (a.trans b.symm)
  ext i
  by_cases l : i < h
  · obtain ⟨j,k,m⟩ := lim i l
    have e : y.bits ∩ Iio j = x.bits ∩ Iio j := (agree j m).2
    simpa only [mem_inter_iff,mem_Iio,k,and_true] using (Set.ext_iff.mp e i).symm
  · exact iff_of_false (fun w => l (a ▸ x.bd w)) (fun w => l (b ▸ y.bd w))

theorem Realization.limit_nodes {A : Arithmetic θ ρ} (S : Realization A)
    (lim : LimitLevel h) {x y : Index ρ} (a : x ∈ S.tree.level h) (b : y ∈ S.tree.level h)
    (agree : ∀ z, S.tree.pred z x → S.tree.pred z y) : x = y := by
  obtain ⟨u,m,e,rfl⟩ := a
  obtain ⟨v,_,k,rfl⟩ := b
  refine congrArg A.code (limit_ext lim e k ?_)
  intro j l
  have lt := l.trans_eq e.symm
  have d : u ≤ cut u.bits j := ⟨lt.le,fits_cut _ _⟩
  exact (S.rel (agree _ ⟨_,S.down m d,u,m,rfl,rfl,lt,d⟩)).2

theorem Realization.root {A : Arithmetic θ ρ} (S : Realization A)
    (first : ∀ i, h ≤ i) : ∃! x, x ∈ S.tree.level h := by
  obtain ⟨x,m⟩ := S.tree.onto h
  refine ⟨x,m,fun y a => S.limit_nodes (fun i l => (l.not_ge (first i)).elim) a m ?_⟩
  intro z g
  obtain ⟨u,v,_,b,l⟩ := S.tree.typed g
  exact (l.not_ge ((S.tree.disjoint b a).le.trans (first u))).elim

end Sealing

namespace Preparation.Batch.Grove
variable {P : Type} [Preorder P] {p : P} {x y : Path P ρ}

theorem Agree.limit (lim : LimitLevel h) (a : ∀ j < h, Agree p j x y) : Agree p h x y := by
  intro i l
  obtain ⟨j,k,m⟩ := lim i l
  exact a j m i k

theorem Agree.root (first : ∀ i, h ≤ i) : Agree p h x y :=
  fun i l => (l.not_ge (first i)).elim

end Preparation.Batch.Grove
end Continuum
