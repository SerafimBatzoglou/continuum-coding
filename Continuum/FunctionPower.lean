import Continuum.FunctionTrace

/-! # Cardinal comparisons with the full internal function space -/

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


theorem ListsMaps.family (list : ListsMaps P I J μ) :
    ∃ F : Index μ → Obj P, maps A B =ᴮ SmallName.family F = ⊤ := by
  obtain ⟨L,fn,onto⟩ := list
  let F (j : Index μ) := (A.prod B).write (Function.uncurry (L j))
  refine ⟨F,?_⟩
  rw [eq_iff_subset_subset,subset_unfold',subset_unfold']
  apply top_unique
  intro p _
  rw [inf_at,all_at,all_at]
  constructor
  · intro x
    apply (imp_at ..).mpr
    intro q _ m
    obtain ⟨sub,total⟩ := trace_function A B m
    apply (family_mem ..).mpr
    intro r d
    obtain ⟨s,k,j,e⟩ := onto _ r ⟨fun i => Value.down _ d (total.total i),
      fun t h => total.single t (h.trans d)⟩
    exact ⟨s,k,j,(A.prod B).reconstruct _ (Value.down _ (k.trans d) sub)
      (fun t => e t.1 t.2)⟩
  · intro x
    apply (imp_at ..).mpr
    intro q _ m
    apply Value.regular
    intro r d
    obtain ⟨s,k,j,e⟩ := (family_mem ..).mp m r d
    exact ⟨s,k,mem_subst (eq_flip e) (eq_refl _ _) (write_function A B (fn j s))⟩

theorem ListsMaps.upper (list : ListsMaps P I J μ) :
    SmallName.Internal.compare (maps A B) (ground P μ.ord) = ⊤ := by
  obtain ⟨F,eq⟩ := list.family A B
  apply top_unique
  intro p _
  obtain ⟨f,hf⟩ := family_cover F (mk_ord_toType _).le p
  apply le_cone.mp
  apply le_iSup_of_le f
  rw [le_cone,cover_iff]
  have mem (x : Obj P) (q : P) := mem_subst (eq_refl x q)
    (show (maps A B =ᴮ SmallName.family F).atCond q from eq.symm ▸ trivial)
  exact ⟨fun x q l m => hf.1 x q l (mem _ _ m),
    fun x y i q l m u => hf.2 x y i q l (mem _ _ m) (mem _ _ u)⟩

theorem maps_lower [Nonempty I] :
    SmallName.Internal.compare (family B.point) (maps A B) = ⊤ := by
  let C (j : J) (_ : I) (k : J) := Value.const P (k = j)
  have fn (j : J) (p : P) : FunctionAt (C j) p :=
    ⟨fun _ => pick_at j rfl,fun _ _ _ _ _ x y => Eq.trans x (Eq.symm y)⟩
  let f (j : J) := (A.prod B).write (Function.uncurry (C j))
  refine compare_lower _ _ f (fun j p => write_function A B (fn j p)) ?_
  intro j k p e
  let i := Classical.choice (inferInstance : Nonempty I)
  have h : ((A.prod B).trace (f k) (i,j)).atCond p :=
    mem_subst (eq_refl _ _) e (entry_mem (f j) (i,j) rfl)
  rw [show f k = (A.prod B).write (Function.uncurry (C k)) from rfl,(A.prod B).trace_write] at h
  exact h

end Continuum.Preparation.Batch
end
