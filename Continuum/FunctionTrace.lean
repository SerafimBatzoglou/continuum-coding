import Continuum.SequenceDecoder

/-! # Reading all members of the internal set of functions -/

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

variable [Nonempty P] (A : Coordinates P I) (B : Coordinates P J) {f : Obj P}


abbrev maps := bSet.functions (family A.point) (family B.point)

theorem product_eq :
    bSet.prod (family A.point) (family B.point) = family (A.prod B).point := by
  change bSet.mk (I × J) (A.prod B).point (fun _ => (⊤ : Value P) ⊓ ⊤) = _
  simp only [inf_top_eq]
  rfl

theorem trace_function (h : (f ∈ᴮ maps A B).atCond p) :
    (f ⊆ᴮ family (A.prod B).point).atCond p ∧
      FunctionAt (Function.curry ((A.prod B).trace f)) p := by
  rw [maps,← le_cone,mem_functions_iff,le_cone,is_function,inf_at,
    is_func',inf_at,product_eq] at h
  refine ⟨h.2,?_,?_⟩
  · have tot := h.1.2
    rw [is_total,all_at] at tot
    intro i
    apply (some_at ..).mpr
    intro q l
    have g := (imp_at ..).mp (tot (A.point i)) q l (family_entry A.point i q)
    obtain ⟨r,k,y,m,d⟩ := (some_at ..).mp g q le_rfl
    obtain ⟨s,c,j,e⟩ := (family_mem ..).mp m r le_rfl
    exact ⟨s,c.trans k,j,mem_subst (pair_of_eq (eq_refl _ _) e) (eq_refl _ _)
      (Value.down _ c d)⟩
  · intro q l i a b x y
    exact B.apart (le_cone.mp (eq_of_is_func_of_eq (le_cone.mpr (Value.down _ l h.1.1))
      (le_cone.mpr (eq_refl (A.point i) q)) (le_cone.mpr x) (le_cone.mpr y)))



theorem write_function {G : I → J → Value P} (h : FunctionAt G p) :
    ((A.prod B).write (Function.uncurry G) ∈ᴮ maps A B).atCond p := by
  rw [maps,← le_cone,mem_functions_iff,le_cone,is_function,inf_at,
    is_func',inf_at,product_eq]
  let F := (A.prod B).write (Function.uncurry G)
  refine ⟨⟨?_,?_⟩,le_cone.mp ((A.prod B).contained _ ▸ le_top)⟩
  · simp only [is_func,all_at,imp,imp_at,inf_at]
    intro v w x y q l m r d e
    apply Value.regular
    intro u t
    obtain ⟨s,c,⟨i,a⟩,g,b⟩ := (raw_member ..).mp m.1 u (t.trans d)
    obtain ⟨o,k,⟨j,z⟩,w',b'⟩ := (raw_member ..).mp m.2 s (c.trans (t.trans d))
    obtain ⟨v₁,v₂⟩ := pair_eq (Value.down _ k b)
    obtain ⟨w₁,w₂⟩ := pair_eq b'
    have or' := k.trans (c.trans t)
    have ij : i = j := A.apart
      (eq_trans (eq_flip v₁) (eq_trans (Value.down _ or' e) w₁))
    subst j
    have az : a = z := h.single o (or'.trans (d.trans l)) i a z (Value.down _ k g) w'
    subst z
    exact ⟨o,k.trans c,eq_trans v₂ (eq_flip w₂)⟩
  · rw [is_total,all_at]
    intro x
    apply (imp_at ..).mpr
    intro q l m
    apply (some_at ..).mpr
    intro r d
    obtain ⟨s,k,i,e⟩ := (family_mem ..).mp m r d
    obtain ⟨t,u,j,g⟩ := (some_at ..).mp (h.total i) s (k.trans (d.trans l))
    exact ⟨t,u.trans k,B.point j,family_entry _ _ _,
      mem_subst (pair_of_eq (eq_flip (Value.down _ u e)) (eq_refl _ _))
        (eq_refl _ _) (entry_mem F (i,j) g)⟩

end Continuum.Preparation.Batch
end
