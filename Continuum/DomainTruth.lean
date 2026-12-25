import Continuum.CertificateTruth

/-! # Reading bounded domains and intermediate terms in the compiled test -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value Language bSet Internal
open Language.Matrix (add)

variable {P : Type} [Preorder P] [Nonempty P] {κ : Cardinal.{0}}
    {α β : Type} {p : P}

variable (v : α → Obj P) {I : Type}

theorem cert_select (inf : ℵ₀ ≤ κ) (g f : Existential (Option α))
    (y : Obj P) (m : Packed κ y)
    (h : ∀ x : Candidates κ P, cert κ (add v x.val) g = x.val =ᴮ y) :
    cert κ v (.ex (g.and f)) = cert κ (add v y) f := by
  rw [cert_ex _ inf]
  simp only [cert_and _ inf,h]
  apply le_antisymm
  · apply iSup_le
    intro x p a
    refine cert_subst _ a.2 ?_
    rintro (_|i)
    · exact a.1
    · exact eq_refl _ _
  · apply le_iSup_of_le (⟨y,m⟩ : Candidates κ P)
    rw [bv_eq_refl,top_inf_eq]

theorem truth_all_family (a : α) (f : Language.Matrix (Option α)) (g : I → Obj P)
    (e : v a = family g) :
    truth (.all a f) v = ⨅ i, truth f (add v (g i)) := by
  rw [all_truth,e]
  simp only [family,bSet.bval,bSet.func,_root_.imp,compl_top,bot_sup_eq]
  rfl

theorem cert_all_family_at (inf : ℵ₀ ≤ κ) (cap : CollectsAt κ P) (a : α)
    (φ : Existential (Option α)) (g : I → Obj P) (e : v a = family g)
    (m : Packed κ (v a)) :
    cert κ v (.all a φ) = ⨅ i, cert κ (add v (g i)) φ := by
  rw [cert_all_at _ inf cap a m,e]
  apply le_antisymm
  · intro p h
    exact (all_at ..).mpr fun i =>
      (imp_at ..).mp ((all_at ..).mp h (g i)) p le_rfl (family_entry g i p)
  · intro p h
    apply (all_at ..).mpr
    intro x
    apply (imp_at ..).mpr
    intro q l u
    apply Value.regular
    intro r k
    obtain ⟨s,d,i,eq⟩ := (family_mem ..).mp u r k
    refine ⟨s,d,cert_subst _ (Value.down _ (d.trans (k.trans l)) ((all_at ..).mp h i)) ?_⟩
    rintro (_|j)
    · exact eq_flip eq
    · exact eq_refl _ _

theorem cert_all_family (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (a : α)
    (φ : Existential (Option α)) (g : I → Obj P) (e : v a = family g)
    (m : Packed κ (v a)) :
    cert κ v (.all a φ) = ⨅ i, cert κ (add v (g i)) φ :=
  cert_all_family_at v inf (cap.here inf) a φ g e m

theorem cert_someOf (inf : ℵ₀ ≤ κ) (a : α)
    (φ : Existential (Option α)) (g : I → Obj P) (e : v a = family g)
    (m : Packed κ (v a)) :
    cert κ v (.ex ((Existential.fromBounded (.mem none (some a))).and φ)) =
      ⨆ i, cert κ (add v (g i)) φ := by
  rw [cert_ex _ inf]
  simp only [cert_and _ inf,cert_fromBounded _ inf,truth,Language.Matrix.add_none,
    Language.Matrix.add_some,e]
  rw [e] at m
  apply le_antisymm
  · apply iSup_le
    intro x p h
    rw [some_at]
    intro q l
    obtain ⟨s,d,i,eq⟩ := (family_mem ..).mp h.1 q l
    refine ⟨s,d,i,cert_subst _ (Value.down _ (d.trans l) h.2) ?_⟩
    rintro (_|j)
    · exact eq
    · exact eq_refl _ _
  · apply iSup_le
    intro i
    apply le_iSup_of_le (⟨g i,m.child i⟩ : Candidates κ P)
    exact fun p h => ⟨family_entry g i p,h⟩

theorem Coordinates.packed_write (inf : ℵ₀ ≤ κ) (A : Coordinates P I)
    (s : #I ≤ κ) (m : ∀ i, Packed κ (A.point i)) (f : I → Value P) :
    Packed κ (A.write f) := Packed.of_members inf s m

/-- When an arbitrary certificate enters only via its trace on the
specified inputs, the compiled existential ranges over every relation. -/
theorem cert_trace (inf : ℵ₀ ≤ κ) (φ : Existential (Option α))
    (A : Coordinates P I) (s : #I ≤ κ) (m : ∀ i, Packed κ (A.point i))
    (F : (I → Value P) → Value P)
    (h : ∀ x : Candidates κ P, cert κ (add v x.val) φ = F (A.trace x.val)) :
    cert κ v (.ex φ) = ⨆ f, F f := by
  rw [cert_ex _ inf]
  simp only [h]
  apply le_antisymm (iSup_le fun _ => le_iSup _ _)
  apply iSup_le
  intro f
  apply le_iSup_of_le (⟨_,A.packed_write inf s m f⟩ : Candidates κ P)
  rw [Coordinates.trace_write]

end Continuum.SmallName
end
