import Continuum.AdjustedOmission
import Continuum.AdjustedGuard
import Continuum.TreeValues

/-! # Quantifying over the adjusted second uncountable cardinal in the fixed formula -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Adjusted.Compiled
open Cardinal Value Language bSet SmallName SmallName.Internal
open Language.Matrix (add)
open Preparation.Batch (width height infinite height_le)
open Preparation.Batch.Arrays (Domain edgesAt)
open SmallName.Compiled (t_mem t_eq t_neg t_and nat_eq slot_eq slot_mem const_neg const_and
  liftH liftH_mem liftH_ord ground_matrix base pres data testRow present omitAt shape c d)
open BooleanTest.Game (pick_at left_at right_at)
open Game

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}

theorem old_le : (ℵ_ 2 : Cardinal.{0}) ≤ width 2 := by
  have h : ℵ₁ ≤ width 1 := by rw [← succ_aleph0]; exact height_le 1
  rw [show (ℵ_ 2 : Cardinal.{0}) = Order.succ ℵ₁ by rw [succ_aleph,one_add_one_eq_two]]
  exact (Order.succ_le_succ h).trans (height_le 2)

theorem wider {x : Obj P} (h : Packed (ℵ_ 2) x) : Packed (width 2) x := by
  obtain ⟨I,sz,g,cl,i,e⟩ := h
  exact ⟨I,sz.trans old_le,g,cl,i,e⟩

theorem liftH_packed (a : Hereditary.H) : Packed (width 2) (liftH P a) :=
  wider (SmallName.Compiled.liftH_packed a)

open Assembly Hereditary Instance Addresses

def args (P : Type) [Preorder P] [Nonempty P] (i : Mu) :=
  bitArgs (ground P (ℵ₁ : Cardinal.{0}).ord) (ground P (height 2).ord) (ground P (indexOrd i))

def env (i : Mu) (t : Obj P) : pres.Slot → Obj P :=
  add (add (args P i) (ground P Ordinal.omega0)) t

def inputs (i : Mu) (t s : Obj P) (δ : Mu) : testRow.Slot → Obj P :=
  add (add (env i t) s) (below P _ δ)

def body (P : Type) [Preorder P] [Nonempty P] (i : Mu) :=
  ⨆ t : Candidates (width 2) P, ⨆ s : Candidates (width 2) P,
    cert (width 2) (env i t.val) present ⊓
      ⨅ δ, cert (width 2) (inputs i t.val s.val δ) omitAt

theorem evaluate (cap : CollectsAt (width 2) P) (i : Mu) :
    cert (width 2) (args P i) TestFormula.formula = body P i := by
  have inf := infinite 2
  have small : Packed (width 2) (ground P Ordinal.omega0) :=
    Packed.ground_packed inf _ (Ordinal.card_omega0.le.trans inf)
  rw [shape,cert_select _ inf _ _ _ small]
  · rw [cert_ex _ inf,body]
    apply iSup_congr
    intro t
    rw [cert_ex _ inf]
    apply iSup_congr
    intro s
    rw [cert_and _ inf,cert_rename]
    apply congrArg (_ ⊓ ·)
    have m : Packed (width 2) (ground P (ℵ₁ : Cardinal.{0}).ord) :=
      Packed.ground_packed inf _ (by rw [card_ord]; exact (Packing.mk_le.trans old_le))
    exact cert_all_family_at (add (env i t.val) s.val) inf cap (some (some c.slot)) omitAt
      (below P (ℵ₁ : Cardinal.{0}).ord) (ground_eq ..) m
  · intro x
    rw [cert_fromBounded _ inf]
    exact Preparation.Batch.wider_omega _ _ inf x.property

variable {I : Type} {a : Ordinal.{0}}

structure Enumeration (a : Ordinal.{0}) (e : I → Obj P) : Prop where
  onto : ∃ f : I → a.ToType, Function.Surjective f ∧ ∀ i, below P a (f i) = e i
  size : a.card ≤ width 2

theorem ordinals (P : Type) [Preorder P] [Nonempty P] (sz : a.card ≤ width 2) :
    Enumeration a (below P a) :=
  ⟨⟨id,Function.surjective_id,fun _ => rfl⟩,sz⟩

theorem naturals (P : Type) [Preorder P] [Nonempty P] :
    Enumeration Ordinal.omega0 (fun i : ℕ => ground P i) := by
  let f : ℕ → Ordinal.omega0.ToType := fun i =>
    Ordinal.ToType.mk ⟨i,Ordinal.natCast_lt_omega0 i⟩
  refine ⟨⟨f,?_,?_⟩,Ordinal.card_omega0.le.trans (infinite 2)⟩
  · intro i
    obtain ⟨n,h⟩ := Ordinal.lt_omega0.mp i.toOrd.property
    refine ⟨n,Ordinal.ToType.mk.symm.injective (Subtype.ext ?_)⟩
    simpa only [f,OrderIso.symm_apply_apply] using h.symm
  · intro i
    simp only [f,below,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]

theorem mu (P : Type) [Preorder P] [Nonempty P] :
    Enumeration (ℵ₁ : Cardinal.{0}).ord (below P (ℵ₁ : Cardinal.{0}).ord) :=
  ordinals P ((card_ord _).le.trans (Packing.mk_le.trans old_le))

theorem kap (P : Type) [Preorder P] [Nonempty P] :
    Enumeration (height 2).ord (below P (height 2).ord) := ordinals P ((card_ord _).le.trans (height_le 2))

variable {e : I → Obj P} (d : Enumeration a e)
    (v : α → Obj P) (b : α)

include d

theorem ball (f : Language.Matrix (Option α)) (h : v b = ground P a) :
    truth (.all b f) v = ⨅ i, truth f (add v (e i)) := by
  obtain ⟨g,s,u⟩ := d.onto
  rw [truth_all_family _ _ _ _ (h.trans (ground_eq ..)),← s.iInf_comp]
  simp only [u]

theorem bex (f : Language.Matrix (Option α)) (h : v b = ground P a) :
    truth (Language.Matrix.ex b f) v = ⨆ i, truth f (add v (e i)) := by
  obtain ⟨g,s,u⟩ := d.onto
  rw [truth_ex _ _ _ _ (h.trans (ground_eq ..)),← s.iSup_comp]
  simp only [u]

theorem each (cap : CollectsAt (width 2) P) (f : Existential (Option α)) (h : v b = ground P a) :
    cert (width 2) v (.all b f) = ⨅ i, cert (width 2) (add v (e i)) f := by
  obtain ⟨g,s,u⟩ := d.onto
  have inf := infinite 2
  have m : Packed (width 2) (v b) := by rw [h]; exact Packed.ground_packed inf a d.size
  rw [cert_all_family_at _ inf cap _ _ _ (h.trans (ground_eq ..)) m,← s.iInf_comp]
  simp only [u]

theorem someOf (f : Existential (Option α)) (h : v b = ground P a) :
    cert (width 2) v (.ex ((Existential.fromBounded (.mem none (some b))).and f)) =
      ⨆ i, cert (width 2) (add v (e i)) f := by
  obtain ⟨g,s,u⟩ := d.onto
  have inf := infinite 2
  have m : Packed (width 2) (v b) := by rw [h]; exact Packed.ground_packed inf a d.size
  rw [cert_someOf _ inf _ _ _ (h.trans (ground_eq ..)) m,← s.iSup_comp]
  simp only [u]

omit d

end Continuum.Adjusted.Compiled
end
