import OmegaAD.LeafNames

/-! Countably many new promises, with no old choice of their levels.
A code for each level is a masked list of sets of words. -/
noncomputable section
namespace OmegaAD.CS
open Continuum Value Set Neutral.Long
variable {P U : Type} [Preorder P]

structure Proposed (P U : Type) [Preorder P] where
  ht : Mix.Name P I
  pay : I → ℕ → Mix.Name P ℚ
  start : U → Mix.Name P I
  dim : U → Mix.Name P ℕ
  row : U → I → Listed P

def CoveredList (w : Proposed P U) (q : P) (x : Sheet P) :=
  (w.ht.val x.ht).atCond q ∧
  (∀ a ≤ x.ht, ∀ j, ((w.pay a j).val (x.pay a j)).atCond q) ∧
  ∃ f : U → Scroll P, range f = x.book ∧ ∀ i,
    ((w.start i).val (f i).start).atCond q ∧ ((w.dim i).val (f i).dim).atCond q ∧
    ∀ a p u, (f i).Row a p u ↔ ∀ r ≤ p, ∃ s ≤ r, (w.row i a).agrees u s

theorem coverList (h : Quiet P) [Countable U] (w : Proposed P U) (p : P) :
    ∃ q ≤ p, ∃ x, CoveredList w q x := by
  let n : Wanted P U := ⟨w.ht,w.pay,w.start,w.dim,fun i a => (w.row i a).mix h⟩
  obtain ⟨q,l,x,t,y,f,k,m⟩ := capture h n p
  refine ⟨q,l,x,t,y,f,k,fun i => ⟨(m i).1,(m i).2.1,?_⟩⟩
  intro a r u
  rw [Scroll.Row,(m i).2.2]
  exact (w.row i a).evaluated h u r

end OmegaAD.CS
