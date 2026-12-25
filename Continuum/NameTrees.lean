module

public import Continuum.NameLaws

/-! # One small ground type representing all names of hereditary size κ -/

@[expose] public section
namespace Continuum.SmallName
open Cardinal Language

variable {κ : Cardinal.{0}} {P R : Type}

/-- In contrast with arbitrary presentations, the slot type at each node
is a subset of a fixed set. The entire inductive type lives in Type 0. -/
inductive Tree (κ : Cardinal.{0}) (P : Type) : Type where
  | node (s : Set (Index κ)) (a : s → P) (x : s → Tree κ P)

def Tree.name : Tree κ P → SmallName κ P
  | .node s a x => .node s ((mk_subtype_le _).trans (mk_ord_toType _).le) a
      (fun i => (x i).name)

variable [Preorder P]

theorem represent (x : SmallName κ P) :
    ∃ t : Tree κ P, ∀ p, same x t.name p := by
  induction x with
  | node I h a x ih =>
    obtain ⟨f⟩ : Nonempty (I ↪ Index κ) := (le_def _ _).mp (h.trans_eq (mk_ord_toType _).symm)
    let e := Equiv.ofInjective f f.injective
    choose t ht using ih
    refine ⟨.node (Set.range f) (a ∘ e.symm) (t ∘ e.symm),fun p => ?_⟩
    rw [Tree.name,same]
    constructor
    · intro i q _ l r rq
      refine ⟨r,le_rfl,e i,?_⟩
      simp only [Function.comp_apply,e.symm_apply_apply]
      exact ⟨rq.trans l,ht _ _⟩
    · intro j q _ l r rq
      exact ⟨r,le_rfl,e.symm j,rq.trans l,ht _ _⟩

variable {U E : Type} [Fintype U] [Fintype E]

theorem trees_iff (κ : Cardinal.{0}) (p : P) (φ : PiTwo U E) :
    forces κ p φ ↔ ∀ x : U → Tree κ P, dense p fun q =>
      ∃ y : E → Tree κ P, check φ.body (Sum.elim (Tree.name ∘ x) (Tree.name ∘ y)) q := by
  constructor
  · intro h x q le
    obtain ⟨r,rq,y,g⟩ := h (Tree.name ∘ x) q le
    choose t ht using fun i => represent (y i)
    refine ⟨r,rq,t,g.congr ?_⟩
    rintro (i|i)
    · exact same.refl _ _
    · exact ht i r
  · intro h x q le
    choose t ht using fun i => represent (x i)
    obtain ⟨r,rq,y,g⟩ := h t q le
    refine ⟨r,rq,Tree.name ∘ y,g.congr ?_⟩
    rintro (i|i)
    · exact (ht i r).symm
    · exact same.refl _ _

end Continuum.SmallName
