import Continuum.InternalClauses
import Continuum.ListValues
import Continuum.SetPower
import Continuum.OrdinalBinders

/-! # The lower bound against arbitrary sets in the hereditary domain -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α : Type} {p q : P} {m : ℕ}
open Iteration.Final Tower.Full
variable {n : ℕ}

abbrev Entry (m : ℕ) (P : Type) [Preorder P] [Nonempty P] := Candidates (base m) P

def atOrd (P : Type) [Preorder P] [Nonempty P] (m : ℕ) (j : Index m) : Entry m P :=
  ⟨below P (base (m+1)).ord j, Packed.ground_packed (aleph0_le_aleph _) _
    (Ordinal.card_le_iff.mpr (by rw [FiniteHeight.succ]; exact j.toOrd.property))⟩

def topSet (P : Type) [Preorder P] [Nonempty P] (m : ℕ) := ground P (base m).ord

def write (x : Points m → Value P) : Entry m P :=
  ⟨(points P m).write x,(points P m).packed_write (aleph0_le_aleph _)
    (mk_ord_toType _).le (fun i => Packed.ground_packed (aleph0_le_aleph _) _
      ((Ordinal.card_le_card i.toOrd.property.le).trans_eq (card_ord _))) x⟩

theorem top_family : topSet P m = family (points P m).point := ground_eq ..

theorem write_sub (x : Points m → Value P) (p : P) :
    ((write x).val ⊆ᴮ topSet P m).atCond p := by
  rw [top_family,write,Coordinates.contained]
  trivial

theorem truth_sub (v : α → Obj P) (x y : α) :
    truth (Language.Matrix.subset x y) v = v x ⊆ᴮ v y := by
  rw [Language.Matrix.subset,truth,subset_unfold']
  rfl

theorem local_ord (cap : Collects (base m) P) (x : Entry m P) (h : (ordinalValue x.val).atCond p) :
    dense p fun q => ∃ j : Index m, (x.val =ᴮ (atOrd P m j).val).atCond q := by
  have a := small_ord (aleph0_le_aleph _) cap _ ((Internal.ordinal_iff ..).mp h)
    (x.property.in_domain (aleph0_le_aleph _) cap le_rfl p)
  rw [FiniteHeight.succ,ground_eq,family_mem] at a
  exact a

theorem local_set {x : Obj P} (h : (x ⊆ᴮ topSet P m).atCond p) :
    (x =ᴮ (write ((points P m).trace x)).val).atCond p := by
  rw [top_family] at h
  exact (points P m).reconstruct _ h (fun _ _ _ => Iff.rfl)

theorem set_ext {x y : Points m → Value P} (h : ∀ i, Same p (x i) (y i)) :
    ((write x).val =ᴮ (write y).val).atCond p := by
  have a := write_sub x p
  rw [top_family] at a
  apply (points P m).reconstruct _ a
  intro i q l
  change _ ↔ ((points P m).trace ((points P m).write x) i).atCond q
  rw [Coordinates.trace_write]
  exact (h i q l).symm

/-- A collection in H(K⁺) can contain arbitrary objects. The real traces of
its entire transitive cover suffice for finding a missing real. -/
theorem fresh (c : Preparation.NamedClauses n P) (X : Entry (n+1) P) :
    ∃ x : Entry (n+1) P, ∀ p, (x.val ⊆ᴮ topSet P 0).atCond p ∧
      ((x.val ∈ᴮ X.val)ᶜ).atCond p := by
  obtain ⟨I,sz,g,cl,i,hi⟩ := X.property
  obtain ⟨e⟩ : Nonempty (I ↪ Points (n+1)) :=
    (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  let A := Coordinates.nat P
  let Y := Function.extend e (fun j => A.trace (g j)) (fun _ _ => ⊥)
  obtain ⟨r,h⟩ := c.lower Y
  have inf := aleph0_le_aleph ((↑(n+1 : ℕ)) : Ordinal.{0})
  have small : Packed (base (n+1)) (A.write r) :=
    A.packed_write inf (mk_nat.le.trans inf) (fun k => Packed.ground_packed inf _
      ((Ordinal.card_le_card (Ordinal.natCast_lt_omega0 k).le).trans
        (Ordinal.card_omega0.le.trans inf))) _
  refine ⟨⟨_,small⟩,fun p => ⟨?_,?_⟩⟩
  · rw [topSet,base0,ord_aleph0,subset_unfold',all_at]
    intro z
    apply (imp_at ..).mpr
    intro q _ hz
    apply Value.regular
    intro s l
    obtain ⟨u,d,k,_,a⟩ := (raw_member ..).mp hz s l
    exact ⟨u,d,mem_subst (eq_flip a) (eq_refl _ _) (mem_lt (Ordinal.natCast_lt_omega0 k) u)⟩
  · intro q _ a
    change (A.write r ∈ᴮ X.val).atCond q at a
    rw [← hi,raw_member] at a
    obtain ⟨s,_,j,_,b⟩ := a q le_rfl
    obtain ⟨t,eq⟩ := cl i j
    rw [← eq] at b
    apply h (e t) s
    intro k u d
    have y : Y (e t) = A.trace (g t) := e.injective.extend_apply ..
    rw [y,← A.trace_write r]
    exact (Internal.eq_iff ..).mp b (A.point k) u d

end Continuum.FiniteHeight.Template.Boolean
end
