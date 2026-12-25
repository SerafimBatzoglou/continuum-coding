import Continuum.AdjustedPowers

/-! # All functions of any shorter ordinal length in one internal set -/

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


variable [Nonempty P] {x : Obj P}

def byLength (P : Type) [Preorder P] [Nonempty P] (i : Index μ) : Obj P :=
  bSet.functions (slot P i) (ground P μ.ord)

def sequences (P : Type) [Preorder P] [Nonempty P] (μ : Cardinal.{0}) : Obj P :=
  bv_union (family (byLength (μ := μ) P))

theorem sequences_at :
    (x ∈ᴮ sequences P μ).atCond p ↔ (⨆ i : Index μ, x ∈ᴮ byLength P i).atCond p := by
  rw [sequences,← le_cone,mem_bv_union_iff,le_cone,some_at,some_at]
  constructor
  · intro h q l
    obtain ⟨r,d,y,m,g⟩ := h q l
    obtain ⟨s,k,i,e⟩ := (family_mem ..).mp m r le_rfl
    exact ⟨s,k.trans d,i,mem_subst (eq_refl _ _) e (Value.down _ k g)⟩
  · intro h q l
    obtain ⟨r,d,i,g⟩ := h q l
    exact ⟨r,d,byLength P i,family_entry _ _ _,g⟩

/-- The length can itself be a name, with no uniform ground decision. -/
theorem sequences_eq (x : Obj P) (μ : Cardinal.{0}) :
    x ∈ᴮ sequences P μ =
      ⨆ a : Obj P, a ∈ᴮ ground P μ.ord ⊓ x ∈ᴮ bSet.functions a (ground P μ.ord) := by
  apply Value.ext
  intro p
  rw [sequences_at,some_at,some_at]
  constructor
  · intro h q l
    obtain ⟨r,d,i,g⟩ := h q l
    exact ⟨r,d,slot P i,mem_lt i.toOrd.property _,g⟩
  · intro h q l
    obtain ⟨r,d,y,m,g⟩ := h q l
    rw [slots] at m
    obtain ⟨s,k,i,e⟩ := (family_mem ..).mp m r le_rfl
    refine ⟨s,k.trans d,i,?_⟩
    rw [byLength,← le_cone,mem_functions_iff,le_cone]
    rw [← le_cone,mem_functions_iff,le_cone] at g
    exact le_cone.mp (bv_rw'' (ϕ := fun a => is_function a (ground P μ.ord) x)
      (le_cone.mpr e) (le_cone.mpr (Value.down _ k g)) B_ext_is_function_left)

theorem StageData.each_length (s : StageData P n) (l : i ≤ n)
    (a : Index (height i)) :
    ∃ F : Index (height i) → Obj P, byLength P a =ᴮ family F = ⊤ := by
  have lt : #a.toOrd.val.ToType < height i :=
    (mk_toType _).trans_lt (lt_ord.mp a.toOrd.property)
  unfold byLength slot
  rw [ground_eq,ground_eq]
  exact (s.short_maps l lt).family (Coordinates.ord P a.toOrd.val)
    (Coordinates.ord P (height i).ord)

end Continuum.Preparation.Batch
end
