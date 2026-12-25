import Continuum.RaisedMaps

/-! # Exchanging small graph witnesses and arbitrary Boolean matrices on the indexed sets -/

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

open Set StationaryName
open Iteration.Final (Same reads reads_iff)
open Values (Separated edges Presents RealizesRelation)
variable {κ μ : Cardinal.{0}} {I J : Type} {x y z f : Obj P}

open Batch (BijAt)
open SmallName.Compiled (graph bijective compare_images Maps agree_at)
variable {A : Listing P I} {B : Listing P J} {g : I → Obj P}

theorem Listing.equal (A : Listing P I) (p : P) : (A.set =ᴮ family A.point).atCond p := by
  apply (Internal.eq_iff ..).mpr
  intro z q _
  rw [family_mem]
  refine ⟨A.localize,fun h => Value.regular _ ?_⟩
  intro r l
  obtain ⟨s,k,i,e⟩ := h r l
  exact ⟨s,k,mem_subst (eq_flip e) (eq_refl _ _) (A.entry i s)⟩

open SmallName.Compiled (tripleCtx bij_value) in
theorem bij_subst {a b u w : Obj P} (l : (a =ᴮ u).atCond p) (r : (b =ᴮ w).atCond p)
    (h : (bij a b f).atCond p) : (bij u w f).atCond p := by
  let L : tripleCtx.Ref Prod.fst := ⟨some false,fun _ => rfl⟩
  let R : tripleCtx.Ref (fun z => z.2.1) := ⟨some true,fun _ => rfl⟩
  let F : tripleCtx.Ref (fun z => z.2.2) := ⟨none,fun _ => rfl⟩
  let v (a b : Obj P) : tripleCtx.Slot → Obj P := fun i => i.elim f (fun t => if t then b else a)
  change (bij (v a b L.slot) (v a b R.slot) (v a b F.slot)).atCond p at h
  change (bij (v u w L.slot) (v u w R.slot) (v u w F.slot)).atCond p
  rw [← bij_value L R F] at h ⊢
  apply truth_subst _ h
  rintro (_|(_|_))
  · exact eq_refl _ _
  · exact l
  · exact r

abbrev matrix (A : Listing P I) (B : Listing P J) (f : Obj P) :=
  graph A.toCoordinates B.toCoordinates f

theorem bij_iff (A : Listing P I) (B : Listing P J) (f : Obj P) :
    (bij A.set B.set f).atCond p ↔ BijAt p (matrix A B f) := by
  have t : (bij A.set B.set f).atCond p ↔ (bij (family A.point) (family B.point) f).atCond p :=
    ⟨bij_subst (A.equal p) (B.equal p),bij_subst (eq_flip (A.equal p)) (eq_flip (B.equal p))⟩
  rw [t,family_bij,bijective,inf_at,inf_at,all_at,all_at,BooleanTest.Eval.injection_at]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,fun q l i j x y => c i j x y q l⟩,
    fun e => ⟨e.total,e.onto,fun i j x y q l => e.exactEq q l i j x y⟩⟩

structure Fits (m : ℕ) (A : Listing P I) : Prop where
  bound : #I ≤ width m
  packed : ∀ i, Packed (width m) (A.point i)

theorem Fits.write (a : Fits m A) (b : Fits m B) (E : I → J → Value P) :
    ∃ f : Candidates (width m) P, matrix A B f.val = E := by
  let D := A.toCoordinates.prod B.toCoordinates
  have sz : #(I × J) ≤ width m := by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' a.bound b.bound).trans_eq (mul_eq_self (infinite m))
  have sm (i : I × J) : Packed (width m) (D.point i) :=
    Packed.pair (infinite m) (a.packed _) (b.packed _)
  let u := Function.uncurry E
  exact ⟨⟨_,D.packed_write (infinite m) sz sm u⟩,funext fun i =>
    funext fun j => congrFun (D.trace_write u) (i,j)⟩

theorem Fits.realize (a : Fits m A) (b : Fits m B) (eq : (family g =ᴮ B.set).atCond p) :
    ∃ f : Candidates (width m) P, OnGraph A p g B.set f.val := by
  obtain ⟨f,w⟩ := a.write b (fun i j => B.point j =ᴮ g i)
  refine ⟨f,fun i => mem_subst (eq_refl _ _) eq (family_entry g i p),?_,?_⟩
  · intro x q l h
    exact (family_mem ..).mp (mem_subst (eq_refl _ _) (eq_flip (Value.down _ l eq)) h)
  intro i x q l hx
  have t (j : J) (r : P) :
      (bSet.pair (A.point i) (B.point j) ∈ᴮ f.val).atCond r ↔ (B.point j =ᴮ g i).atCond r := by
    change (matrix A B f.val i j).atCond r ↔ _
    rw [w]
  constructor
  · intro h
    apply Value.regular
    intro u k
    obtain ⟨s,d,j,e⟩ := B.localize hx u k
    exact ⟨s,d,eq_trans e ((t j s).mp (mem_subst (pair_of_eq (eq_refl _ _) e) (eq_refl _ _)
      (Value.down _ (d.trans k) h)))⟩
  · intro h
    apply Value.regular
    intro u k
    obtain ⟨s,d,j,e⟩ := B.localize hx u k
    exact ⟨s,d,mem_subst (pair_of_eq (eq_refl _ _) (eq_flip e)) (eq_refl _ _)
      ((t j s).mpr (eq_trans (eq_flip e) (Value.down _ (d.trans k) h)))⟩

end Continuum.FiniteHeight.Raised
end
