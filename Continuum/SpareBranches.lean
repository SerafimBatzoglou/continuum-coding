import Continuum.SelectedChain

/-! # A new branch would give an antichain of siblings in a spare tree -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing FiniteHeight.Tower.Eval
open FiniteHeight (base Points)
variable {i m : ℕ} {θ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {A : Arithmetic θ (base i)} {Z : I → Stem (base i) → Value P}
    {p : P} {N : Stem (base i) → Value P} {π : Projection R P} {C : I → Value R}

open Stem

theorem equal_bits {s t : Stem (base i)} (c : Compatible s t)
    {j} (l : j < s.ht) (k : j < t.ht) : j ∈ s.bits ↔ j ∈ t.bits := by
  obtain ⟨v,u,w⟩ := c
  rw [← show v.bits ∩ Iio s.ht = s.bits from u.2,← show v.bits ∩ Iio t.ht = t.bits from w.2]
  simp [l,k]

theorem comparable (b : Through (relation A N) p)
    {s t : Stem (base i)} {x y : P}
    (h : b.D s.ht (A.code s) x) (g : b.D t.ht (A.code t) y)
    (c : Compatible x y) : Compatible s t := by
  obtain ⟨z,l,k⟩ := c
  rcases lt_trichotomy s.ht t.ht with e|e|e
  · obtain ⟨_,_,_,_,a,d,_,v⟩ := (pred_at A).mp (b.coherent e h g z l k)
    obtain rfl := A.code.injective a
    obtain rfl := A.code.injective d
    exact ⟨_,v,le_rfl⟩
  · rw [e] at h
    obtain rfl := A.code.injective (b.unique h g ⟨z,l,k⟩)
    exact ⟨_,le_rfl,le_rfl⟩
  · obtain ⟨_,_,_,_,a,d,_,v⟩ := (pred_at A).mp (b.coherent e g h z k l)
    obtain rfl := A.code.injective a
    obtain rfl := A.code.injective d
    exact ⟨_,le_rfl,v⟩

theorem no_path (h : Displayed A N) (cc : StemCC N p) (b : Through (relation A N) p) :
    False := by
  let D (j : Points i) (s : Stem (base i)) (q : P) := (N s).atCond q ∧ j < s.ht ∧
    ∃ x ≥ q, ∃ t : Stem (base i), b.D t.ht (A.code t) x ∧ j < t.ht ∧
      (j ∈ s.bits ↔ j ∉ t.bits) ∧ ∀ k < j, (k ∈ s.bits ↔ k ∈ t.bits)
  have many (j q) (l : q ≤ p) : ∃ r ≤ q, ∃ s, D j s r := by
    let _ := A.high.no_max
    obtain ⟨k,u⟩ := exists_gt j
    obtain ⟨x,d,v,g⟩ := b.dense k q l
    obtain ⟨t,m,rfl,rfl⟩ := (level_at A).mp (b.level g)
    obtain ⟨r,e,a,y,f⟩ := h x t.ht
    obtain ⟨_,w,hw,fit⟩ := (f r le_rfl _ le_rfl).mp (Value.down _ e m)
    obtain ⟨z,hz,agree,opp⟩ := a.split w hw j (u.trans_le y)
    refine ⟨r,e.trans d,cut z t.ht,(f r le_rfl (cut z t.ht) le_rfl).mpr (Approx.project hz y),
      u,x,e,t,g,u,?_,?_⟩
    · rw [← show w ∩ Iio t.ht = t.bits from fit]
      simpa [cut,u] using opp
    · intro k v
      rw [← show w ∩ Iio t.ht = t.bits from fit]
      have a' : z ∩ Iio j = w ∩ Iio j := agree
      simpa [cut,v,v.trans u] using Set.ext_iff.mp a' k
  have bad {j k s t x y} (u : j < k) (a : D j s x) (d : D k t y)
      (c : Compatible x y) (m : Compatible s t) : False := by
    obtain ⟨_,l,r,e,v,f,z,opp,_⟩ := a
    obtain ⟨_,g,o,w,b',f',z',_,ok⟩ := d
    obtain ⟨q,qx,qy⟩ := c
    have same := equal_bits (comparable b f f' ⟨q,qx.trans e,qy.trans w⟩) z (u.trans z')
    exact iff_not_self (((same.trans (ok j u).symm).trans
      (equal_bits m l (u.trans g)).symm).trans opp)
  obtain ⟨j,k,n,_,_,_,_,a,d,c,m⟩ := cc D many (fun _ _ _ e => e.1)
  rcases lt_or_gt_of_ne n with u|u
  · exact bad u a d c m
  · obtain ⟨q,l,v⟩ := c
    obtain ⟨s,x,y⟩ := m
    exact bad u d a ⟨q,v,l⟩ ⟨s,y,x⟩

end Continuum.Preparation
end
