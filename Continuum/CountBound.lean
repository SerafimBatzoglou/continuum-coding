import Continuum.InternalClaim
import Flypitch4.Zfc

/-! # An antichain bound controls forced distinct families in internally covered sets -/

noncomputable section
open scoped Flypitch
namespace Continuum.SmallName
open Cardinal Language Value

variable {κ : Cardinal.{0}} {P : Type} [Preorder P] [Nonempty P]
open scoped bSet
open bSet
variable {p q : P}

variable {X : Type}

omit [Nonempty P] in
theorem ccc_count (inf : ℵ₀ ≤ κ) (cap : AntichainBound κ P) (l : X → Index κ) (a : X → P)
    (h : ∀ i j, l i = l j → Compatible (a i) (a j) → i = j) : #X ≤ κ := by
  have bound (k : Index κ) : #{i // l i = k} ≤ κ := by
    let b : {i // l i = k} → P := fun i => a i.val
    have unique (i j) (g : Compatible (b i) (b j)) : i = j :=
      Subtype.ext (h i j (i.property.trans j.property.symm) g)
    have anti : (Set.range b).Pairwise Incompatible := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne both
      exact ne (congrArg b (unique i j both))
    have inj : Function.Injective b :=
      fun i j eq => unique i j ⟨b i,le_rfl,eq.le⟩
    have e := mk_range_eq_of_injective inj
    simp only [Cardinal.lift_id] at e
    exact e.ge.trans
      (cap _ anti)
  rw [← Cardinal.mk_congr (Equiv.sigmaFiberEquiv l),mk_sigma]
  apply (sum_le_mk_mul_iSup _).trans
  rw [mk_ord_toType]
  exact (mul_le_mul' le_rfl (ciSup_le' bound)).trans_eq (mul_eq_self inf)

theorem covered_bound (inf : ℵ₀ ≤ κ) (cap : Collects κ P)
    {z f : Obj P} (cover : CoveredAt κ z f p)
    (x : X → Obj P) (mem : ∀ i, (x i ∈ᴮ z).atCond p)
    (sep : ∀ i j q, q ≤ p → (x i =ᴮ x j).atCond q → i = j) : #X ≤ κ := by
  let S (l : Index κ) := {q : P | q ≤ p ∧ ∃ i, (bSet.pair (x i) (slot P l) ∈ᴮ f).atCond q}
  obtain ⟨q,l,t,sub,sm,pred⟩ := cap.select inf (mk_ord_toType _).le S p
  let B := Σ i, ↥(t i)
  choose val hit using fun a : B => (sub a.1 a.2.property).2
  have full : Function.Surjective val := by
    intro i
    obtain ⟨s,k,j,h⟩ := cover.1 (x i) p le_rfl (mem i) q l
    obtain ⟨r,m,z,d,e⟩ := pred j s k ⟨k.trans l,i,h⟩
    let a : B := ⟨j,r,m⟩
    have zp := d.trans (k.trans l)
    refine ⟨a,sep _ _ z zp ?_⟩
    exact cover.2 _ _ j z zp (Value.down _ zp (mem _)) (Value.down _ zp (mem _))
      (Value.down _ e (hit a)) (Value.down _ d h)
  exact (mk_le_of_surjective full).trans sm

end Continuum.SmallName
end
