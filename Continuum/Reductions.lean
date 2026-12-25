module

public import Continuum.ProjectedBlock
public import Mathlib.Order.Hom.CompleteLattice

/-! # Reductions for arbitrary complete homomorphisms between Boolean completions -/

@[expose] public section
noncomputable section
namespace Continuum.BooleanTest
open SmallName Value Set Test

variable {P : Type} [Preorder P] {V : Type}

variable {S : Type} [Preorder S]

abbrev Map (S P : Type) [Preorder S] [Preorder P] :=
  CompleteLatticeHom (Value S) (Value P)

namespace Map
variable (F : Map S P) {p : P} {s : S}

def Reduces (p : P) (s : S) := ∀ b : Value S, (F b).atCond p → b.atCond s

theorem reduction (p : P) : ∃ s, Reduces F p s := by
  let D := {b : Value S | (F b).atCond p}
  let a : Value S := ⨅ b : D, b.val
  have h : (F a).atCond p := by
    rw [show a = ⨅ b : D, b.val from rfl,map_iInf,all_at]
    exact fun b => b.property
  by_contra! no
  have e : a = ⊥ := by
    apply Value.ext
    intro s
    exact iff_of_false (fun ha => no s fun b hb => (all_at _ _).mp ha ⟨b,hb⟩) id
  rw [e,map_bot] at h
  exact h

theorem realize (red : Reduces F p s) {b : Value S} (hb : b.atCond s) :
    ∃ q ≤ p, (F b).atCond q := by
  by_contra! no
  have hn : (F bᶜ).atCond p := by
    rw [← (IsCompl.map F (isCompl_compl (x := b))).compl_eq]
    exact no
  exact red _ hn s le_rfl hb

abbrev Support (F : Map S P) := {q : P × S // Reduces F q.1 q.2}

def down : Projection (Support F) S where
  proj u := u.val.2
  mono _ _ h := h.2
  lift u t tu := ⟨⟨(u.val.1,t),fun b h => b.down tu (u.property b h)⟩,
    ⟨le_rfl,tu⟩,le_rfl⟩

theorem refine_reduction (u : Support F) {q : P} (h : q ≤ u.val.1)
    (hit : (F (cone u.val.2)).atCond q) :
    ∃ v : Support F, v ≤ u ∧ v.val.1 = q := by
  obtain ⟨s,hs⟩ := reduction F q
  obtain ⟨t,ts,tu⟩ := hs _ hit s le_rfl
  exact ⟨⟨(q,t),fun b hb => b.down ts (hs _ hb)⟩,⟨h,tu⟩,rfl⟩

theorem restrict (u : Support F) :
    ∃ q ≤ u.val.1, (F (cone u.val.2)).atCond q :=
  realize F u.property (le_cone.mp le_rfl)

end Map

end Continuum.BooleanTest
end
