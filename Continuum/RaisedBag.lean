import Continuum.RaisedLookup

/-! # Packing the list of initial-segment witnesses and the row certificate -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and Binary project lex isoGraph bij imageLt agree
  rectangle rectangle_inclusion tag tagged sumSet sum_inclusion)
open Preparation
open Preparation.Batch (width infinite height_le)
open Values (pointAt at_rank Reads reads_lex)

variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α β : Type} {p q : P}
variable {Γ Δ : Type 1} {C : Context m Γ} {D : Context m Δ}
    {a b d : Γ → V m} {v : C.Slot → Obj P} {x y : Obj P}
open Iteration.Final BooleanTest
variable {i n : ℕ} {ρ : Cardinal.{0}}


open Set StationaryName
open Values (at_all at_ex guard_sup guard_inf)
variable {κ μ : Cardinal.{0}}

open Batch.Grove (Bits Proper Branch)
open Tower Tower.Syntax

open Template Template.Boolean

variable {F : Language.Matrix (Params (n+1))}
    {B : NodeAt (n+2) → Name (Batch.height (n+1)) P}
    {a : Fin (n+2) → α} {b : Fin (n+1) → α} {v : α → Obj P}

theorem levels_small (i : Fin (m+1)) : Packed (width m) (levels P m i) :=
  Packed.ground_packed (infinite m) _ ((card_ord _).le.trans
    (width_bound (Nat.le_of_lt_succ i.isLt)))

theorem good_list (s : Batch.Basis P n 0) (i : Fin (n+1)) (p : P) :
    ∃ l : Entry (n+1) P, (lists (levels P (n+1) i.succ)
      (levels P (n+1) i.castSucc) l.val).atCond p := by
  choose f sz t using fun j : NodeAt (i.val+1) =>
    escape_graph s i.isLt.le j.toOrd.property p
  have bound : #(NodeAt (i.val+1)) ≤ width (n+1) :=
    (mk_ord_toType _).le.trans (width_bound i.isLt)
  have pack := Packed.of_family (infinite (n+1)) f bound sz
  refine ⟨⟨_,pack⟩,(all_at ..).mpr fun y => (imp_at ..).mpr fun q l h =>
    (some_at ..).mpr ?_⟩
  change (y ∈ᴮ topSet P (i.val+1)).atCond q at h
  rw [top_family] at h
  intro r k
  obtain ⟨s,u,j,e⟩ := (family_mem ..).mp h r k
  exact ⟨s,u,f j,family_entry f j s,inj_subst (eq_flip e) (eq_refl _ _)
    (Value.down _ (u.trans (k.trans l)) (t j))⟩

theorem wrap_finite (s : Batch.Basis P n 0) {I : Type} [Finite I] (g : I → Entry (n+1) P) (p : P) :
    ∃ Z f : Entry (n+1) P, TransitiveAt Z.val p ∧ CoveredAt (Batch.height (n+1)) Z.val f.val p ∧
      ∀ i, ((g i).val ∈ᴮ Z.val).atCond p := by
  have small := Packed.of_family (infinite (n+1)) (objects g)
    (mk_lt_aleph0.le.trans (infinite (n+1))) (fun i => (g i).property)
  obtain ⟨Z,f,t,tr,c,pack⟩ := Batch.packed_cover (infinite _) (height_le _)
    (s.levels.collapsed _ le_rfl) _ small p
  have sz : Packed (width (n+1)) Z := pack.child (some none)
  have sf : Packed (width (n+1)) f := pack.child (some (some none))
  exact ⟨⟨Z,sz⟩,⟨f,sf⟩,tr,c,fun i => tr _ _ p le_rfl t (family_entry (objects g) i p)⟩

theorem level_check (v : α → Obj P) (a : Fin ((n+1)+1) → α)
    (b : Fin (n+1) → α) (e : v ∘ a = levels P (n+1))
    (h : ∀ i, (lists (levels P (n+1) i.succ) (levels P (n+1) i.castSucc) (v (b i))).atCond p) :
    (truth (FiniteHeight.check a b) v).atCond p := by
  have e' (i) : v (a i) = levels P (n+1) i := congrFun e i
  have sz : Packed (width (n+1)) (v (a 0)) := (e' 0).symm ▸ levels_small 0
  rw [FiniteHeight.check,truth,inf_at,Batch.wider_omega v _ (infinite _) sz,e',
    every_truth]
  constructor
  · rw [levels,Fin.val_zero,Batch.height,ord_aleph0]
    exact eq_refl _ _
  intro i
  rw [truth,truth_ordinal,truth,Compiled.t_mem,list_truth,e',e']
  exact ⟨(Internal.ordinal_iff ..).mpr (ground_ord _ _),
    mem_lt (ord_strictMono (Batch.height_strict (Nat.lt_succ_self _))) _,h i⟩

theorem lookup_complete (s : Batch.Basis P n 0) (i x d w : Entry (n+1) P)
    (h : (rowValue F i.val x.val d.val w.val).atCond p) :
    ∃ u : Entry (n+1) P, (truth (Lookup.formula F).check
      (add (Lookup.params (topSet P (n+1)) i.val x.val d.val) u.val)).atCond p := by
  obtain ⟨Z,f,tr,c,t⟩ := wrap_finite s ![i,x,d,w] p
  choose l hl using fun j : Fin (n+1) => good_list s j p
  let T : Fin 3 → Entry (n+1) P := ![w,Z,f]
  let J := Fin ((n+1)+1) ⊕ Fin (n+1) ⊕ Fin 3
  let A : J → Entry (n+1) P :=
    Sum.elim (fun i => ⟨_,levels_small i⟩) (Sum.elim l T)
  let bag := family (objects A)
  have pack : Packed (width (n+1)) bag := Packed.of_family (infinite (n+1)) _
    (mk_lt_aleph0.le.trans (infinite (n+1))) (fun j => (A j).property)
  refine ⟨⟨bag,pack⟩,?_⟩
  dsimp only [Lookup.formula]
  refine give_vec (objects A) (Sum.inl : Fin ((n+1)+1) → J) rfl ?_
  refine give_vec (objects A) (fun j : Fin (n+1) => (Sum.inr (.inl j) : J)) rfl ?_
  refine give_vec (objects A) (fun j : Fin 3 => (Sum.inr (.inr j) : J)) rfl ?_
  apply (raw_at F i.val x.val d.val bag (levels P (n+1)) (objects l) (objects T) p).mpr
  refine ⟨level_check _ _ _ rfl hl,eq_refl _ _,tr,c,t 0,t 1,t 2,t 3,?_⟩
  rw [rawGraph,graph_truth _ _ _ _ _ _ _ rfl]
  exact h

end Continuum.FiniteHeight.Raised
end
