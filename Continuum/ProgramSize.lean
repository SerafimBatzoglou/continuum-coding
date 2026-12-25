import Continuum.RepeatedNames

/-! # Small dense codes for the combined order and all the potential prefix books -/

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

open BooleanTest StationaryName
variable {R : Type} [Preorder R] {π : Projection R P} {r : R}


open Set

open Fol TableOrder
open Grove (Levels bits moveTree)
open Iteration.Prescribe (compose)
open FiniteHeight.Values (Jech32 Jech615)
variable {m : ℕ}

variable {k : ℕ}

open Iteration.Prescribe (compose_cc)

open Iteration (Plan)
open Iteration.Prescribe (LabelsAt)
open Iteration.Blocks (Coord block digit slot past initial earlier)
open Bottom (Base head)
local notation "λ₁" => height (m+2)
local notation "K₁" => height (m+1)
variable {V : Type}

open Iteration.Prescribe (Combined FinitePart extension_refl)
open Iteration.ListName (code_size cohen)
open Iteration (Raw)

theorem width_mu (m : ℕ) : ℵ₁ ≤ width (m+2) := by
  rw [← succ_aleph0]
  exact (height_le 1).trans (increasing.monotone (by omega))

theorem vertex_codes (sz : #V ≤ width (m+2)) : #(FinitePart V) ≤ width (m+2) := by
  obtain ⟨e⟩ := (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  have j : Function.Injective (Q.push (l := fun _ : Set V => ∅) (fun _ => ∅) e) :=
    fun x y h => by simpa using congrArg (Q.pull (fun _ : Set V => ∅) e) h
  let _ : Infinite (Index (width (m+2))) := aleph0_le_mk_iff.mp
    ((infinite _).trans_eq (mk_ord_toType _).symm)
  exact (mk_le_of_injective j).trans (Q.size.trans_eq (mk_ord_toType _))

theorem base_dense (den : DenseSize (width (m+2)) P) (sz : #V ≤ width (m+2)) (L : LabelsAt P V) :
    DenseSize (width (m+2)) (FinalBase m L) := by
  obtain ⟨D,size,dense⟩ := den
  let Y := Cohen (Index λ₁ × ℕ) Bool
  let f (x : (D × FinitePart V) × Y) : FinalBase m L := (⟨x.1.1.val,x.1.2⟩,x.2)
  have big := infinite (m+2)
  have c : #Y ≤ width (m+2) := cohen big
    (Iteration.ListName.prod big ((mk_ord_toType _).le.trans (height_le _)) (mk_le_aleph0.trans big))
    (mk_le_aleph0.trans big)
  refine ⟨range f,mk_range_le.trans (Iteration.ListName.prod big
    (Iteration.ListName.prod big size (vertex_codes sz)) c),?_⟩
  rintro ⟨⟨p,u⟩,v⟩
  obtain ⟨q,h,d⟩ := dense p
  exact ⟨_,mem_range_self ((⟨q,h⟩,u),v),⟨⟨d,extension_refl _ _⟩,le_rfl⟩⟩

theorem address_bound (m : ℕ) : #(Places m) ≤ width (m+2) :=
  (Iteration.Blocks.size (height_reg (m+1)).unct.le
    (height_strict (Nat.lt_succ_self (m+1))).le).trans (height_le _)

variable {L : LabelsAt P V} {T : Iteration.Trees (FinalBase m L) (Places m)}

theorem total_dense (s : Scope P m 1) (sz : #V ≤ width (m+2)) (D : Plan T) :
    DenseSize (width (m+2)) D.Cond := by
  obtain ⟨S,a,dense⟩ := base_dense s.density sz L
  let U := {r : D.Cond | r.val.base ∈ S}
  let f (x : U) : Iteration.Code S (Places m) := (⟨x.val.val.base,x.property⟩,x.val.val.code.2)
  choose g ok using fun z : range f => z.property
  let rep (z : range f) := (g z).val
  refine ⟨range rep,mk_range_le.trans ((mk_set_le _).trans
    (code_size (width_mu m) a (address_bound m))),?_⟩
  intro y
  obtain ⟨u,h,v⟩ := dense y.val.base
  have d := Raw.strengthen (a := y.val) v
  let z : U := ⟨⟨_,y.property.shrink d Subset.rfl⟩,h⟩
  let j : range f := ⟨_,mem_range_self z⟩
  obtain ⟨x,b⟩ := Prod.mk.inj (ok j)
  have l : rep j ≤ z.val := Raw.equiv (Prod.ext (congrArg Subtype.val x) b)
  exact ⟨_,mem_range_self j,l.trans d⟩

end Continuum.Preparation.Batch
end
