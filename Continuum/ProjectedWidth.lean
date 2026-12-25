import Continuum.ProjectedSplits

/-! # Bounding all the intervals of divergence by a single level -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

namespace BranchLift
open Stem
variable {τ : Cardinal.{0}} {r : R} (b : Through (lifted π (relation A N)) r)

theorem intervals (reg : RegularHeight τ) (cl : ShortClosed τ P) (lt : τ < base i)
    (points : StationaryName.ClosurePoints (base i) P)
    (no : ∀ q ≤ π.proj r, ¬ Nonempty (Through (relation A N) q)) :
    ∃ F : Index τ → DecisionRow (π.proj r) (Witness b),
      (∀ j k, j < k → InOrder (fun a d => a.2 < d.1) (F j) (F k)) ∧
      ∃ q ≤ π.proj r, ∃ h, ∀ j a, Compatible a.val q → ((F j).val a).2 < h := by
  have ex : Extensible τ (π.proj r) (Witness b) (fun a d => a.2 < d.1) := by
    intro q l s sz
    obtain ⟨j,h⟩ := A.high.strict_bound (sz.trans lt) (fun x : s => x.val.2)
    obtain ⟨u,d,k,m⟩ := find_split b no l j
    exact ⟨u,d,(j,k),m,fun y hy => h ⟨y,hy⟩⟩
  obtain ⟨F,e⟩ := ex.series reg cl
  let D (j : Index τ) (_ k : Points i) (x : P) :=
    ∃ a, x ≤ a.val ∧ ((F j).val a).2 = k
  obtain ⟨o⟩ := Index.nonempty A.high.unct.le
  obtain ⟨q,l,h,u,k⟩ := points _ ((mk_ord_toType _).trans_lt lt) D (by
    rintro j _ _ _ _ _ ⟨a,v,rfl⟩ ⟨d,w,rfl⟩ ⟨z,c,g⟩
    have eq : a = d := Subtype.ext (by
      by_contra ne
      exact (F j).row.anti a.property d.property ne ⟨z,c.trans v,g.trans w⟩)
    rw [eq]) (π.proj r) o
  refine ⟨F,e,q,l,h,?_⟩
  rintro j a ⟨z,d,g⟩
  exact k j _ u _ z g ⟨a,d,rfl⟩

def Possible (b : Through (lifted π (relation A N)) r) (h : Points i) (p : P)
    (s : Stem (base i)) := s.ht = h ∧ ∃ x, b.D s.ht (A.code s) x ∧ Compatible p (π.proj x)

theorem few (reg : RegularHeight τ) (cl : ShortClosed τ P) (cc : π.QuotientCC τ)
    (p : P) (h : Points i) :
    ∃ q ≤ p, #({s | Possible b h q s}) < τ := by
  let W (a : Stem (base i) × R) (q : P) := q ≤ π.proj a.2 ∧
    a.1.ht = h ∧ b.D a.1.ht (A.code a.1) a.2
  obtain ⟨q,l,s,sm,m⟩ := few_labels reg cl cc Prod.fst Prod.snd p W
    (fun _ _ g => g.1) (by
      rintro ⟨x,y⟩ ⟨z,w⟩ q v _ _ ⟨_,a,f⟩ ⟨_,c,g⟩ u d k _ _ _ _
      change x.ht = h at a
      change z.ht = h at c
      simp only [a,c] at f g
      exact A.code.injective (b.unique f g ⟨u,d,k⟩))
  refine ⟨q,l,(mk_le_mk_of_subset (show {s | Possible b h q s} ⊆ s from ?_)).trans_lt sm⟩
  rintro u ⟨e,y,g,t,d,v⟩
  exact m t d (u,y) ⟨v,e,g⟩

theorem raise_node {d : Points i × Points i} (a : Witness b d p) {h} (l : d.2 < h) :
    ∃ x y, Possible b h p x ∧ Possible b h p y ∧ Diverge d x y := by
  obtain ⟨_,x,y,s,t,v,w,c,k,e,f,u,z,o,g,j,m,n,zz,ne,sv,tw⟩ := a
  have extend {x : R} {s : Stem (base i)} (v : p ≤ π.proj x) (c : b.D s.ht (A.code s) x)
      (e : s.ht = d.2) : ∃ y, Possible b h p y ∧ y ≤ s := by
    obtain ⟨r',a',d'⟩ := π.lift x p v
    obtain ⟨z',b',y,g',c'⟩ := node b h (a'.trans (b.below c))
    exact ⟨y,⟨g',z',c',_,(π.mono b').trans d',le_rfl⟩,
      extends_node b c c' ⟨z',b'.trans a',le_rfl⟩ (e.le.trans (l.le.trans g'.ge))⟩
  obtain ⟨s',a,l'⟩ := extend v c e
  obtain ⟨t',d,k'⟩ := extend w k f
  exact ⟨s',t',a,d,u,z,o,g,j,m,n,zz,ne,l'.trans sv,k'.trans tw⟩

end BranchLift

end Continuum.Preparation
end
