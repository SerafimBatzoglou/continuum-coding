import Continuum.AdjustedEvaluation

/-! # Building a monochromatic embedding from coherent unrefuted replies -/

noncomputable section
open scoped Flypitch
namespace Continuum.Adjusted.Game
open Cardinal Value SmallName SmallName.Internal BooleanTest
open Preparation.Batch (width height infinite height_le FunctionAt)
open Preparation.Batch.Arrays (Domain edgesAt)
open Preparation.Batch.Arrays.Eval (coloring coloring_at avoids embedding ordinalTest)
open BooleanTest.Eval (active edge injection_at orderName)
open BooleanTest.Game (Positions Replies Play Clear left_at right_at pick_at)

attribute [local instance 3000] LinearOrder.toDecidableEq

abbrev Pos := Positions Domain

variable {P : Type} [Preorder P] {p q : P} {D : Pos → P → Prop}
    {t : ℕ → Value P} {L : Domain → Domain → Domain → Value P} {c : Domain → Mu → Value P}

structure Rules (D : Pos → P → Prop) (t : ℕ → Value P)
    (L : Domain → Domain → Domain → Value P) (c : Domain → Mu → Value P)
    : Prop extends Replies D (active t) where
  clash : ∀ s p i j a, (i,a) ∈ s → (j,a) ∈ s → i ≠ j → D s p
  different : ∀ s p i j a b v, (i,a) ∈ s → (j,b) ∈ s →
    (c a v).atCond p → (c b v).no.atCond p → D s p
  failure : ∀ s p i j k a b d, (i,a) ∈ s → (j,b) ∈ s → (k,d) ∈ s →
    (edge t i j k).atCond p → (L a b d).no.atCond p → D s p

variable (R : Rules D t L c) (A : Play D (active t) p)
include R

theorem one_color (col : FunctionAt c p) :
    ∃ q ≤ p, ∃ v, ∀ i a r, r ≤ q → (A.graph i a).atCond r → (c a v).atCond r := by
  by_cases h : ∃ i a q, q ≤ p ∧ (A.graph i a).atCond q
  · obtain ⟨i,a,q,l,m⟩ := h
    obtain ⟨s,k,v,on⟩ := (some_at ..).mp (col.total a) q l
    refine ⟨s,k.trans l,v,?_⟩
    intro j b r d y
    apply Value.regular
    intro u f
    obtain ⟨w,e,on'|off⟩ := casesAt (c b v) u
    · exact ⟨w,e,on'⟩
    · obtain ⟨z,g,S,a',x',y',_⟩ := A.pair (Value.down _ (d.trans k) m) y w (e.trans f)
      exact False.elim (a' z le_rfl (R.different S z i j a b v x' y'
        (Value.down _ (g.trans (e.trans (f.trans d))) on) (Value.down _ g off)))
  · exact ⟨p,le_rfl,Classical.choice mu_nonempty,
      fun i a r l m => False.elim (h ⟨i,a,r,l,m⟩)⟩

theorem graph_copy (col : FunctionAt c p) :
    ∃ q ≤ p, ∃ v, (embedding t L c v A.graph).atCond q := by
  obtain ⟨q,l,v,same⟩ := one_color R A col
  refine ⟨q,l,v,?_⟩
  simp only [embedding,inf_at,all_at,imp_at,injection_at,and_imp]
  refine ⟨fun i r d => A.total i r (d.trans l),same,?_,?_⟩
  · intro i j a b r _ x y
    obtain ⟨s,_,S,h,m,n,u⟩ := A.pair x y r le_rfl
    refine ⟨u,?_⟩
    rintro rfl
    exact by_contra fun ne => h s le_rfl (R.clash S s i j a m n ne)
  · intro i j k a b d r _ e x y z
    apply Value.regular
    intro u f
    obtain ⟨w,g,h|off⟩ := casesAt (L a b d) u
    · exact ⟨w,g,h⟩
    · obtain ⟨v,b',S,a',m,n,o⟩ := A.triple x y z w (g.trans f)
      exact False.elim (a' v le_rfl (R.failure S v i j k a b d m n o
        (Value.down _ (b'.trans (g.trans f)) e) (Value.down _ b' off)))

theorem refutations (col : FunctionAt c p) (no : (avoids t L c).atCond p) :
    dense p (D ∅) := by
  intro q l
  by_contra! h
  have colors : FunctionAt c q := (coloring_at ..).mp (Value.down _ l ((coloring_at ..).mpr col))
  let A := Play.run R.toReplies (show Clear D ∅ q from h)
  obtain ⟨r,d,v,b⟩ := graph_copy R A colors
  exact no r (d.trans l) (le_cone.mp (le_iSup_of_le v
    (le_iSup_of_le A.graph (le_cone.mpr b))))

end Continuum.Adjusted.Game
end
