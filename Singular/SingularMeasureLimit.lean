import SingularCohenResult
/-! Small forcing preserves measurability. First construct the measure on
Boolean characteristic functions by taking the unique almost constant value. -/
noncomputable section
namespace Singular.LiftMeasure
open Cardinal Ordinal Set Continuum Preparation
variable {δ : Cardinal.{0}} {P : Type} [Preorder P]
abbrev Carrier (δ : Cardinal.{0}) := Continuum.Index δ

structure Measure (δ : Cardinal.{0}) where
  unct : ℵ₀ < δ
  U : Ultrafilter (Carrier δ)
  free : ∀ x, ({x} : Set (Carrier δ)) ∉ U
  complete : ∀ {I : Type}, #I < δ → ∀ f : I → Set (Carrier δ),
    (∀ i, f i ∈ U) → (⋂ i, f i) ∈ U

variable (m : Measure δ) (small : #P < δ)

include small in
theorem concentrated (m : Measure δ) (f : Carrier δ → Value P) :
    ∃ v, {i | f i = v} ∈ m.U := by
  classical
  let A (p : P) := {i | (f i).atCond p}
  let B (p : P) := if A p ∈ m.U then A p else (A p)ᶜ
  have l (p : P) : B p ∈ m.U := by
    unfold B
    split
    · assumption
    · exact Ultrafilter.compl_mem_iff_notMem.mpr (by assumption)
  have d := m.complete small B l
  obtain ⟨j,h⟩ := Ultrafilter.nonempty_of_mem d
  refine ⟨f j,Filter.mem_of_superset d ?_⟩
  intro i k
  apply Value.ext
  intro p
  have a := mem_iInter.mp k p
  have b := mem_iInter.mp h p
  by_cases t : A p ∈ m.U
  · simp only [B,ite_eq_left t] at a b
    exact iff_of_true a b
  · simp only [B,ite_eq_right t] at a b
    exact iff_of_false a b

def mean (m : Measure δ) (small : #P < δ) (f : Carrier δ → Value P) :=
  (concentrated small m f).choose

theorem almost (m : Measure δ) (small : #P < δ) (f : Carrier δ → Value P) :
    {i | f i = mean m small f} ∈ m.U := (concentrated small m f).choose_spec

theorem exactMean (m : Measure δ) (small : #P < δ) {f : Carrier δ → Value P}
    {v : Value P} (h : {i | f i = v} ∈ m.U) : mean m small f = v := by
  obtain ⟨i,a,b⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem (almost m small f) h)
  exact Eq.trans (Eq.symm a) b

theorem constMean (m : Measure δ) (small : #P < δ) (v : Value P) :
    mean m small (fun _ => v) = v :=
  exactMean _ _ (by simp; exact Filter.univ_mem)

theorem pointMean (m : Measure δ) (small : #P < δ) (x : Carrier δ) :
    mean m small (fun i => Value.const P (i = x)) = ⊥ := by
  apply exactMean
  apply Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr (m.free x))
  intro i k
  apply Value.ext
  exact fun _ => iff_of_false k id

theorem compMean (m : Measure δ) (small : #P < δ) (f : Carrier δ → Value P) :
    mean m small (fun i => (f i)ᶜ) = (mean m small f)ᶜ := by
  apply exactMean
  exact Filter.mem_of_superset (almost m small f)
    (fun i t => congrArg (fun v : Value P => vᶜ) t)

theorem infMean (m : Measure δ) (small : #P < δ) {J : Type} (b : #J < δ)
    (f : J → Carrier δ → Value P) :
    mean m small (fun i => ⨅ j, f j i) = ⨅ j, mean m small (f j) := by
  apply exactMean
  apply Filter.mem_of_superset (m.complete b _ fun j => almost m small (f j))
  intro i k
  exact iInf_congr fun j => mem_iInter.mp k j

theorem respects (m : Measure δ) (small : #P < δ) {p : P}
    {f g : Carrier δ → Value P}
    (h : ∀ i, ∀ q ≤ p, (f i).atCond q → (g i).atCond q) (t : (mean m small f).atCond p) :
    (mean m small g).atCond p := by
  obtain ⟨i,a,b⟩ := Ultrafilter.nonempty_of_mem
    (Filter.inter_mem (almost m small f) (almost m small g))
  change f i = _ at a
  change g i = _ at b
  rw [← b]
  exact h i p le_rfl (a.symm ▸ t)

theorem preserved (inf : ℵ₀ ≤ δ) (small : #P < δ) : Preserved P δ := by
  intro α l p f _ single onto
  let S := α.ToType × ↥(Iic p)
  have b : #S < δ := by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact mul_lt_of_lt inf ((mk_toType α).trans_lt (lt_ord.mp l))
      ((mk_le_of_injective Subtype.val_injective).trans_lt small)
  have hits (j : Carrier δ) : ∃ t : S, (f t.1 j).atCond t.2.val := by
    obtain ⟨s,k,i,t⟩ := (Value.some_at ..).mp (onto j) p le_rfl
    exact ⟨(i,⟨s,k⟩),t⟩
  choose g h using hits
  have inj : Function.Injective g := by
    intro i j eq
    have a := h i
    rw [eq] at a
    exact single _ (g j).2.property _ _ _ a (h j)
  exact b.not_ge ((mk_ord_toType _).symm.le.trans (mk_le_of_injective inj))

end Singular.LiftMeasure
end
