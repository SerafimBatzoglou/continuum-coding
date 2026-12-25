import Continuum.FreshValues

/-! # The two possible output bits, allowing names that vary by condition -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α : Type} {p q : P} {m : ℕ}
open Iteration.Final Tower.Full
variable {n : ℕ}

def bit (d : Value P) : Entry m P :=
  ⟨(one P).write (fun _ => d),(one P).packed_write (aleph0_le_aleph _)
    (mk_le_aleph0.trans (aleph0_le_aleph _)) (fun _ =>
      Packed.ground_packed (aleph0_le_aleph _) ((0 : ℕ) : Ordinal)
        (by simp)) _⟩

def z (P : Type) [Preorder P] [Nonempty P] := ground P ((0 : ℕ) : Ordinal)

theorem no_z (x : Obj P) (p : P) : ¬ (x ∈ᴮ z P).atCond p := by
  intro h
  obtain ⟨_,_,a,l,_⟩ := (mem_ground ..).mp h p le_rfl
  exact not_lt_of_ge (by simp : ((0 : ℕ) : Ordinal) ≤ a) l

theorem empty_truth (v : α → Obj P) (a : α) : truth (empty a) v = v a =ᴮ z P := by
  rw [empty,truth,truth_exists]
  simp only [truth,Language.Matrix.add_none,bv_eq_refl,inf_top_eq]
  apply Value.ext
  intro p
  rw [Internal.eq_iff]
  constructor
  · intro h x q d
    exact iff_of_false (fun u => h q d (le_cone.mp (le_iSup_of_le x (le_cone.mpr u))))
      (no_z x q)
  · intro h q d a
    obtain ⟨r,k,w,u⟩ := (some_at ..).mp a q le_rfl
    exact no_z w r ((h w r (k.trans d)).mp u)

def singletonValue (y : Obj P) :=
  (y =ᴮ z P)ᶜ ⊓ ⨅ x : Obj P, x ∈ᴮ y ⟹ x =ᴮ z P

theorem unit_truth (v : α → Obj P) (a : α) : truth (unitBit a) v = singletonValue (v a) := by
  rw [unitBit,truth,truth,empty_truth,truth]
  simp only [empty_truth,Language.Matrix.add_none,singletonValue]

theorem bit_value (d : Value P) :
    (z P ∈ᴮ (bit (m := m) d).val) = d :=
  congrFun ((one P).trace_write (fun _ => d)) ()

theorem bit_ext {d e : Value P} (h : Same p d e) :
    ((bit (m := m) d).val =ᴮ (bit (m := m) e).val).atCond p := by
  refine (one P).reconstruct _ (x := (bit (m := m) d).val) ?_ ?_
  · rw [bit,Coordinates.contained]
    trivial
  · intro _ q l
    change e.atCond q ↔ (z P ∈ᴮ (bit (m := m) d).val).atCond q
    rw [bit_value]
    exact (h q l).symm

theorem bit_empty (d : Value P) : ((bit (m := m) d).val =ᴮ z P) = dᶜ := by
  apply Value.ext
  intro p
  rw [Internal.eq_iff]
  constructor
  · intro h q l a
    rw [← bit_value (m := m) d] at a
    exact no_z _ _ ((h _ q l).mp a)
  · intro h x q l
    refine iff_of_false (fun a => ?_) (no_z x q)
    obtain ⟨r,u,_,b,_⟩ := (raw_member ..).mp a q le_rfl
    exact h r (u.trans l) b

theorem bit_unit (d : Value P) : singletonValue (bit (m := m) d).val = d := by
  rw [singletonValue,bit_empty,compl_compl]
  apply inf_eq_left.mpr
  intro p _
  apply (all_at ..).mpr
  intro x
  apply (imp_at ..).mpr
  intro q _ h
  apply Value.regular
  intro r l
  obtain ⟨t,k,_,_,e⟩ := (raw_member ..).mp h r l
  exact ⟨t,k,e⟩

theorem local_bit {y : Obj P} (h : (y =ᴮ z P ⊔ singletonValue y).atCond p) :
    (y =ᴮ (bit (m := m) (z P ∈ᴮ y)).val).atCond p := by
  apply (one P).reconstruct _ _ (fun _ _ _ => Iff.rfl)
  rw [subset_unfold',all_at]
  intro x
  apply (imp_at ..).mpr
  intro q l a
  apply Value.regular
  intro r k
  obtain ⟨s,u,g|g⟩ := h r (k.trans l)
  · exact False.elim (no_z _ _ (mem_subst (eq_refl _ _) g (Value.down _ (u.trans k) a)))
  · have e := (imp_at ..).mp ((all_at ..).mp g.2 x) s le_rfl (Value.down _ (u.trans k) a)
    exact ⟨s,u,mem_subst (eq_flip e) (eq_refl _ _) (family_entry (one P).point () s)⟩

end Continuum.FiniteHeight.Template.Boolean
end
