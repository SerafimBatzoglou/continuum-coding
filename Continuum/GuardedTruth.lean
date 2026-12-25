import Continuum.WitnessBag

/-! # Uniformity of the actual witness guard at all larger heights -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Value Cardinal Language bSet Internal

variable {P : Type} [Preorder P] [Nonempty P] {κ χ : Cardinal.{0}}
    {α : Type} (v : α → Obj P) (φ : Existential α)

/-- Truth of an existential formula restricting the witness to D. -/
def existsIn (D : Obj P → Value P) :=
  ⨆ w : Obj P, D w ⊓ truth φ.check (Language.Matrix.add v w)

theorem guard_by (c : α) (k : v c = ground P κ.ord) {μ : Cardinal.{0}} (inf : ℵ₀ ≤ μ)
    (size : ∀ x, small x (ground P κ.ord) = x ∈ᴮ domain μ P)
    (witness : ∀ x : Obj P, Packed μ x → ∀ p : P,
      ∃ z f : Obj P, (x ∈ᴮ z).atCond p ∧ TransitiveAt z p ∧ CoveredAt κ z f p ∧
        Packed μ ({x,z,f} : Obj P))
    (D : Obj P → Value P) (admits : ∀ x, Packed μ x → D x = ⊤) :
    existsIn v (φ.fromSmall c) D =
      existsIn v φ (fun x => x ∈ᴮ domain μ P) := by
  apply Value.ext
  intro p
  rw [existsIn,existsIn,some_at,some_at]
  constructor
  · intro h q l
    obtain ⟨s,d,bag,_,m⟩ := h q l
    rw [truth_guard,some_at] at m
    obtain ⟨a,t,w,_,u⟩ := m s le_rfl
    obtain ⟨b,g,z,_,o⟩ := (some_at ..).mp u a le_rfl
    obtain ⟨r,j,f,_,hit⟩ := (some_at ..).mp o b le_rfl
    rw [guard,k] at hit
    refine ⟨r,j.trans (g.trans (t.trans d)),w,?_,hit.2.2.2⟩
    rw [← size]
    exact le_cone.mp (le_iSup_of_le z (le_iSup_of_le f
      (le_cone.mpr ⟨hit.2.1,hit.1,hit.2.2.1⟩)))
  · intro h q l
    obtain ⟨s,d,u,m,ok⟩ := h q l
    obtain ⟨r,j,w,a,e⟩ := small_local inf m s le_rfl
    have eq (i) : (Language.Matrix.add v u i =ᴮ Language.Matrix.add v w i).atCond r := by
      cases i
      · exact e
      · exact eq_refl _ _
    have wgood := truth_subst φ.check (Value.down _ j ok) eq
    obtain ⟨z,f,wz,tr,cv,pack⟩ := witness _ a r
    let bag : Obj P := {w,z,f}
    have mw : (w ∈ᴮ bag).atCond r := by
      rw [show bag = insert w ({z,f} : Obj P) from rfl,mem_insert1,bv_eq_refl,top_sup_eq]
      trivial
    have mz : (z ∈ᴮ bag).atCond r := by
      rw [show bag = insert w ({z,f} : Obj P) from rfl,mem_insert1,mem_two,bv_eq_refl,
        top_sup_eq,sup_top_eq]
      trivial
    have mf : (f ∈ᴮ bag).atCond r := by
      rw [show bag = insert w ({z,f} : Obj P) from rfl,mem_insert1,mem_two,bv_eq_refl,
        sup_top_eq,sup_top_eq]
      trivial
    refine ⟨r,j.trans d,bag,by rw [admits bag pack]; trivial,?_⟩
    rw [truth_guard,← le_cone]
    refine le_iSup_of_le w (le_inf (le_cone.mpr mw) (le_iSup_of_le z
      (le_inf (le_cone.mpr mz) (le_iSup_of_le f (le_inf (le_cone.mpr mf) ?_)))))
    rw [le_cone,guard,k]
    exact ⟨(transitive_iff ..).mpr tr,wz,(cover_iff ..).mpr cv,wgood⟩

theorem guard_in (c : α) (k : v c = ground P κ.ord) (inf : ℵ₀ ≤ κ) (cap : Collects κ P)
    (D : Obj P → Value P) (admits : ∀ x, Packed κ x → D x = ⊤) :
    existsIn v (φ.fromSmall c) D =
      existsIn v φ (fun x => x ∈ᴮ domain κ P) :=
  guard_by v φ c k inf (small_eq inf cap) (fun _ h => h.witness inf) D admits

/-- Membership in H(χ) by transitive covers of size strictly below χ. -/
def hereditary (χ : Cardinal.{0}) (x : Obj P) :=
  ⨆ μ : Cardinal.{0}, ⨆ _ : μ < χ, small x (ground P μ.ord)

theorem admits_packed (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (lt : κ < χ)
    (x : Obj P) (a : Packed κ x) : hereditary χ x = ⊤ := by
  apply top_unique
  apply le_iSup_of_le κ
  apply le_iSup_of_le lt
  rw [small_eq inf cap]
  exact fun p _ => a.in_domain inf cap le_rfl p

theorem guard_hereditary (c : α) (k : v c = ground P κ.ord)
    (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (lt : κ < χ) :
    existsIn v (φ.fromSmall c) (hereditary χ) = existsIn v φ (fun x => x ∈ᴮ domain κ P) :=
  guard_in v φ c k inf cap _ (admits_packed inf cap lt)

open Language.Assembly Language.TestFormula in
theorem uniform_at (cap : Collects (ℵ_ 2) P) (hχ : ℵ_ 3 ≤ χ) (i : Mu) :
    let args := bitArgs (ground P (ℵ₁ : Cardinal.{0}).ord)
      (ground P (ℵ_ 2).ord) (ground P (indexOrd i))
    existsIn args uniform (hereditary χ) =
      existsIn args formula (fun x => x ∈ᴮ domain (ℵ_ 2) P) :=
  guard_hereditary _ _ Bit.k rfl (aleph0_le_aleph 2) cap
    ((show (ℵ_ 2 : Cardinal.{0}) < ℵ_ 3 by
      simpa [FiniteHeight.base] using FiniteHeight.strict (show 2 < 3 by omega)).trans_le hχ)

end Continuum.SmallName
end
