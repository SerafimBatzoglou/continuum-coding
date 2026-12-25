import Continuum.RaisedPointedPack

/-! # Injecting the range of a small family into the indexing ordinal -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Raised
open Preparation
open Batch (width height_le infinite height_infinite)
open Values (pointAt at_rank image_value bij_value extFailure downSequence defect Presents RealizesRelation Separated edges)
open Cardinal Value Language SmallName SmallName.Internal bSet BooleanTest.Game
open Language.Matrix (add)
open SmallName.Compiled (t_mem t_eq t_neg t_and bij imageLt agree)
open Iteration.Final (reads Same reads_iff)
open BooleanTest (lit)


variable {P : Type} [Preorder P] [Nonempty P] {m : ℕ} {α : Type} {p q : P}
variable {Γ : Type 1} {C : Context m Γ} {a b d : Γ → V m}
    {v : C.Slot → Obj P} {x y z r s : Obj P}

variable {f : Obj P} {g h : NodeAt m → Obj P} {i j : NodeAt m}

open Values (Jech32 EmbedsRange transfer_transitive include_range transitive_union)
variable {J : Type} (Y : J → Obj P) (H : Batch.Hits P (Batch.height m) J)

/-- The least address reading a name equal to Y j. The collapse can repeat
an address value, and different entries of Y can become equal on a cone. -/
def readsEqual (j : J) (i : NodeAt m) : Value P := H.select (fun k => Y j =ᴮ Y k) i

def firstMatch (j : J) (i : NodeAt m) : Value P :=
  readsEqual Y H j i ⊓ (⨆ k : Set.Iio i, readsEqual Y H j k.val)ᶜ

theorem match_total (j : J) (p : P) : (⨆ i, firstMatch Y H j i).atCond p := by
  apply (some_at ..).mpr
  intro q _
  let S := {i | ∃ r ≤ q, (readsEqual Y H j i).atCond r}
  obtain ⟨t,l,u,h⟩ := H.onto j q
  have ne : S.Nonempty := ⟨u,t,l,(H.eval h _).mpr (eq_refl _ _)⟩
  obtain ⟨i,⟨r,d,b⟩,least⟩ := wellFounded_lt.has_min S ne
  refine ⟨r,d,i,b,?_⟩
  intro v k a
  obtain ⟨w,o,y,c⟩ := (some_at ..).mp a v le_rfl
  exact least y.val ⟨w,o.trans (k.trans d),c⟩ y.property

theorem match_mono {a b : J} (u : (firstMatch Y H a i).atCond p)
    (v : (firstMatch Y H b j).atCond p) (h : (Y a =ᴮ Y b).atCond p) : i ≤ j := by
  by_contra! bad
  obtain ⟨q,l,k,z,e⟩ := (some_at ..).mp v.1 p le_rfl
  apply u.2 q l
  exact pick_at (⟨j,bad⟩ : Set.Iio i) ((H.eval z _).mpr (eq_trans (Value.down _ l h) e))

theorem range_embedding (p : P) : EmbedsRange p Y (firstMatch Y H) := by
  refine ⟨fun j => match_total Y H j p,?_⟩
  intro a b i j q _ u v
  refine ⟨fun h => le_antisymm (match_mono Y H u v h) (match_mono Y H v u (eq_flip h)),?_⟩
  rintro rfl
  apply Value.regular
  intro r d
  obtain ⟨s,k,x,l,h⟩ := (some_at ..).mp u.1 r d
  have e : (Y b =ᴮ Y x).atCond s := (H.eval l _).mp (Value.down _ (k.trans d) v.1)
  exact ⟨s,k,eq_trans h (eq_flip e)⟩

variable (lev : Batch.AdjustedLevels P m)
include lev

theorem enumerate_transitive (cb : Jech32) (p : P) (a : Packed (width m) x) :
    dense p fun q => ∃ g : NodeAt m → Obj P, Separated q g ∧
      TransitiveAt (family g) q ∧ (x ∈ᴮ family g).atCond q := by
  obtain ⟨I,size,F,c,i,rfl⟩ := a
  let pts := fun i : NodeAt m => pointAt P i
  let Z := Sum.elim F pts
  have sz : #(I ⊕ NodeAt m) ≤ width m := by
    rw [mk_sum,lift_id,lift_id,mk_ord_toType]
    exact (add_le_add size (height_le m)).trans_eq (add_eq_self (infinite m))
  obtain ⟨j⟩ := lev.collapsed m le_rfl _ sz
  have sep : Separated p pts := fun _ _ _ _ h => slot_eq h
  have inside (i : NodeAt m) : (pts i ∈ᴮ family Z).atCond p := family_entry Z (.inr i) p
  intro q l
  obtain ⟨r,b,g,u,h⟩ := cb p Z pts (firstMatch Z j) sep inside (range_embedding Z j p) q l
  have tr : TransitiveAt (family pts) r := by
    have t : topSet P m = family pts := ground_eq ..
    rw [← t]
    exact ground_transitive _ _
  exact ⟨r,b,g,u,transfer_transitive (transitive_union F pts (closed_transitive F c r) tr)
    (eq_flip h),mem_subst (eq_refl _ _) (eq_flip h) (family_entry Z (.inl i) r)⟩

theorem rooted_presentation (cb : Jech32) (p : P) (a : Packed (width m) x) :
    dense p fun q => ∃ g : NodeAt m → Obj P, RealizesRelation q (edges g) g ∧
      (x =ᴮ g (origin m)).atCond q := by
  classical
  intro q l
  obtain ⟨r,b,g,u,tr,h⟩ := enumerate_transitive lev cb p a q l
  obtain ⟨s,k,i,w⟩ := (family_mem ..).mp h r le_rfl
  let e := Equiv.swap (origin m) i
  have eq : (family g =ᴮ family (g ∘ e)).atCond s := by
    rw [Internal.eq_iff]
    intro y t _
    exact ⟨include_range _ e.symm (fun j => by simp),include_range _ e (fun _ => rfl)⟩
  exact ⟨s,k.trans b,g ∘ e,
    ⟨fun i j t d h => e.injective (u _ _ _ (d.trans k) h),
      transfer_transitive (fun _ _ _ d => tr _ _ _ (d.trans k)) eq,.refl _ _⟩,
    by simpa only [Function.comp_apply,e,Equiv.swap_apply_left] using w⟩

end Continuum.FiniteHeight.Raised
end
