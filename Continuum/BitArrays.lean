import Continuum.IteratedArithmetic

/-! # Coding whole matrices of bits by a single subset of the predecessor -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet
open BooleanTest.Game (pick_at left_at right_at)
variable {P X Y I : Type} [Preorder P] [Preorder X] [Preorder Y]
    {κ μ ρ : Cardinal.{0}} {i j n : ℕ}

open Iteration.Final (Same reads reads_iff)
open BooleanTest (lit)
variable {J : Type} {p q : P}


/-- One list for *all* matrix names, with simultaneous equality on a
single stronger condition. Neither coordinate is decided in advance. -/
def ListsBits (P I J : Type) [Preorder P] (μ : Cardinal.{0}) :=
  ∃ B : Index μ → I → J → Value P, ∀ (X : I → J → Value P) (p : P),
    ∃ q ≤ p, ∃ j, ∀ a b, Same q (B j a b) (X a b)

def Hits.restore (h : Hits P κ I) (G : Index κ → Value P) (i : I) :=
  ⨆ t, h.R t i ⊓ G t

theorem Hits.restore_eq (h : Hits P κ I) (X : I → Value P) (i : I) :
    h.restore (h.select X) i = X i := by
  apply Value.ext
  intro p
  constructor
  · intro m
    apply Value.regular
    intro q l
    obtain ⟨r,k,t,u,v⟩ := (some_at ..).mp m q l
    exact ⟨r,k,(h.eval u X).mp v⟩
  · intro m
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,t,u⟩ := h.onto i q
    exact ⟨r,k,t,u,(h.eval u X).mpr (Value.down _ (k.trans l) m)⟩

theorem Hits.lists (h : Hits P κ (I × J)) (e : Enumerates P κ μ) :
    ListsBits P I J μ := by
  obtain ⟨B,all⟩ := e
  refine ⟨fun j a b => h.restore (B j) (a,b),fun X p => ?_⟩
  let W := h.select (Function.uncurry X)
  obtain ⟨q,l,j,eq⟩ := all W p
  refine ⟨q,l,j,fun a b r k => ?_⟩
  have rwX : X a b = h.restore W (a,b) := (h.restore_eq (Function.uncurry X) (a,b)).symm
  simp only [rwX,Hits.restore,some_at]
  exact ⟨fun g s d => by
    obtain ⟨t,v,i,m,n⟩ := g s d
    exact ⟨t,v,i,m,(eq i t (v.trans (d.trans k))).mp n⟩,
    fun g s d => by
      obtain ⟨t,v,i,m,n⟩ := g s d
      exact ⟨t,v,i,m,(eq i t (v.trans (d.trans k))).mpr n⟩⟩

theorem StageData.matrices (s : StageData P n) (l : i < n)
    (a : #I < height (i+1)) (b : #J < height (i+1)) :
    ListsBits P I J (height (i+1)) := by
  have sz : #(I × J) ≤ width i :=
    Iteration.ListName.prod (infinite _) (Order.lt_succ_iff.mp a) (Order.lt_succ_iff.mp b)
  obtain ⟨h⟩ := s.collapsed _ l.le _ sz
  exact h.lists (s.arithmetic _ l)

end Continuum.Preparation.Batch
end
