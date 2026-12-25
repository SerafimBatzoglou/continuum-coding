import Continuum.LookupSlots

/-! # Small lookup witnesses assembled from a verified row -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Iteration.Final Tower.Eval BooleanTest.Game

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {m n : ℕ}
    {F : Language.Matrix (Params m)}
open Language.Matrix (add)
variable {α : Type} {v : α → Obj P} {a : Fin (m+1) → α} {b : Fin m → α}

theorem wrap_finite {I : Type} [Finite I] (g : I → Entry m P) (p : P) :
    ∃ Z f : Entry m P, TransitiveAt Z.val p ∧ CoveredAt (base m) Z.val f.val p ∧
      ∀ i, ((g i).val ∈ᴮ Z.val).atCond p := by
  have small := Packed.of_family (aleph0_le_aleph _) (objects g)
    (mk_lt_aleph0.le.trans (aleph0_le_aleph _)) (fun i => (g i).property)
  obtain ⟨Z,f,t,tr,c,pack⟩ := small.witness (aleph0_le_aleph _) p
  have sz : Packed (base m) Z := pack.child (some none)
  have sf : Packed (base m) f := pack.child (some (some none))
  exact ⟨⟨Z,sz⟩,⟨f,sf⟩,tr,c,fun i => tr _ _ p le_rfl t (family_entry (objects g) i p)⟩

theorem level_check (cap : Collects (base m) P) (v : α → Obj P) (a : Fin (m+1) → α)
    (b : Fin m → α) (e : v ∘ a = levels P m)
    (h : ∀ i, (lists (levels P m i.succ) (levels P m i.castSucc) (v (b i))).atCond p) :
    (truth (FiniteHeight.check a b) v).atCond p := by
  have e' (i) : v (a i) = levels P m i := congrFun e i
  have sz : Packed (base m) (v (a 0)) := (e' 0).symm ▸ levels_small 0
  rw [FiniteHeight.check,truth,inf_at,truth_omega v _ (aleph0_le_aleph _) cap sz,e',
    every_truth]
  constructor
  · rw [levels,Fin.val_zero,base0,ord_aleph0]
    exact eq_refl _ _
  intro i
  rw [truth,truth_ordinal,truth,Compiled.t_mem,list_truth,e',e']
  exact ⟨(Internal.ordinal_iff ..).mpr (ground_ord _ _),
    mem_lt (ord_strictMono (FiniteHeight.strict (Nat.lt_succ_self _))) _,h i⟩

theorem give_vec {I : Type} {j : α} {f : Language.Matrix (α ⊕ Fin n)}
    (y : I → Obj P) (t : Fin n → I) (eq : v j = family y)
    (h : (truth f (Sum.elim v (y ∘ t))).atCond p) :
    (truth (Language.Matrix.vec j f) v).atCond p := by
  rw [truth_vec _ _ _ _ eq]
  exact pick_at t h

theorem lookup_complete (cap : Collects (base m) P) (i x d w : Entry m P)
    (h : (rowValue F i.val x.val d.val w.val).atCond p) :
    ∃ u : Entry m P, (truth (Lookup.formula F).check
      (add (Lookup.params (topSet P m) i.val x.val d.val) u.val)).atCond p := by
  obtain ⟨Z,f,tr,c,t⟩ := wrap_finite ![i,x,d,w] p
  choose l hl using fun j : Fin m => good_list j p
  let T : Fin 3 → Entry m P := ![w,Z,f]
  let J := Fin (m+1) ⊕ Fin m ⊕ Fin 3
  let A : J → Entry m P :=
    Sum.elim (fun i => ⟨_,levels_small i⟩) (Sum.elim l T)
  let bag := family (objects A)
  have pack : Packed (base m) bag := Packed.of_family (aleph0_le_aleph _) _
    (mk_lt_aleph0.le.trans (aleph0_le_aleph _)) (fun j => (A j).property)
  refine ⟨⟨bag,pack⟩,?_⟩
  dsimp only [Lookup.formula]
  refine give_vec (objects A) (Sum.inl : Fin (m+1) → J) rfl ?_
  refine give_vec (objects A) (fun j : Fin m => (Sum.inr (.inl j) : J)) rfl ?_
  refine give_vec (objects A) (fun j : Fin 3 => (Sum.inr (.inr j) : J)) rfl ?_
  apply (raw_at F i.val x.val d.val bag (levels P m) (objects l) (objects T) p).mpr
  refine ⟨level_check cap _ _ _ rfl hl,eq_refl _ _,tr,c,t 0,t 1,t 2,t 3,?_⟩
  rw [rawGraph,graph_truth _ _ _ _ _ _ _ rfl]
  exact h

end Continuum.FiniteHeight.Template.Boolean
end
