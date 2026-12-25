import Continuum.MatrixGuard
import Continuum.GroundOrdinal

/-! # Small transitive covers for the packed witnesses in the fixed test -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.SmallName
open Cardinal Value bSet Internal

variable {P : Type} [Preorder P] [Nonempty P] {κ μ : Cardinal.{0}}
    {I : Type} {x y : Obj P}

def Packed (κ : Cardinal.{0}) (x : Obj P) :=
  ∃ (I : Type), #I ≤ κ ∧ ∃ g : I → Obj P, ClosedFamily g ∧ ∃ j, g j = x

namespace Packed

theorem of_members (inf : ℵ₀ ≤ κ) (s : #x.type ≤ κ)
    (m : ∀ i, Packed κ (x.func i)) : Packed κ x := by
  unfold Packed at m
  choose J sz g cl top eq using m
  let D := Unit ⊕ (Σ i, J i)
  let f : D → Obj P := Sum.elim (fun _ => x) (fun t => g t.1 t.2)
  have bound : #(Σ i, J i) ≤ κ := by
    rw [mk_sigma]
    exact (sum_le_mk_mul_iSup _).trans ((mul_le_mul' s (ciSup_le' sz)).trans_eq (mul_eq_self inf))
  refine ⟨D,?_,f,?_,.inl (),rfl⟩
  · rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add (mk_le_aleph0.trans inf) bound).trans_eq (add_eq_self inf)
  · rintro (_|⟨i,k⟩) j
    · exact ⟨.inr ⟨j,top j⟩,eq j⟩
    · obtain ⟨l,hl⟩ := cl i k j
      exact ⟨.inr ⟨i,l⟩,hl⟩

theorem of_family (inf : ℵ₀ ≤ κ) (g : I → Obj P) (s : #I ≤ κ)
    (m : ∀ i, Packed κ (g i)) : Packed κ (family g) :=
  of_members inf s m

theorem ground_packed (inf : ℵ₀ ≤ κ) (a : Ordinal.{0}) (le : a.card ≤ κ) :
    Packed κ (ground P a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [ground_eq]
    apply of_family inf _ (by rw [mk_toType]; exact le)
    intro i
    exact ih _ i.toOrd.property ((Ordinal.card_le_card i.toOrd.property.le).trans le)

theorem two (inf : ℵ₀ ≤ κ) (a : Packed κ x) (b : Packed κ y) :
    Packed κ ({x,y} : Obj P) := by
  apply of_members inf
  · change #(Option (Option PEmpty)) ≤ κ
    exact mk_le_aleph0.trans inf
  · rintro (_|(_|i))
    · exact a
    · exact b
    · exact nomatch i

theorem single (inf : ℵ₀ ≤ κ) (a : Packed κ x) :
    Packed κ ({x} : Obj P) := by
  apply of_members inf
  · change #(Option PEmpty) ≤ κ
    exact mk_le_aleph0.trans inf
  · rintro (_|i)
    · exact a
    · exact nomatch i

theorem pair (inf : ℵ₀ ≤ κ) (a : Packed κ x) (b : Packed κ y) :
    Packed κ (bSet.pair x y) :=
  two inf (single inf a) (two inf a b)

theorem bag (inf : ℵ₀ ≤ κ) {z f : Obj P} (a : Packed κ x) (b : Packed κ z)
    (c : Packed κ f) : Packed κ ({x,z,f} : Obj P) := by
  apply of_members inf
  · change #(Option (Option (Option PEmpty))) ≤ κ
    exact mk_le_aleph0.trans inf
  · rintro (_|(_|(_|i)))
    · exact a
    · exact b
    · exact c
    · exact nomatch i

theorem in_domain_at (inf : ℵ₀ ≤ κ) (cap : CollectsAt μ P) (le : κ ≤ μ)
    (a : Packed κ x) (p : P) : (x ∈ᴮ domain μ P).atCond p := by
  obtain ⟨I,sz,g,cl,i,rfl⟩ := a
  apply domain_at (inf.trans le) cap
  intro q _
  obtain ⟨f,hf⟩ := family_cover g (sz.trans le) q
  exact ⟨q,le_rfl,family g,f,family_entry g i q,closed_transitive g cl q,hf⟩

theorem in_domain (inf : ℵ₀ ≤ κ) (cap : Collects κ P) (le : κ ≤ μ)
    (a : Packed κ x) (p : P) : (x ∈ᴮ domain μ P).atCond p :=
  in_domain_at inf ((cap.mono le).here (inf.trans le)) le a p

end Packed

theorem Packed.witness (inf : ℵ₀ ≤ κ) (a : Packed κ x) (p : P) :
    ∃ z f : Obj P, (x ∈ᴮ z).atCond p ∧ TransitiveAt z p ∧ CoveredAt κ z f p ∧
      Packed κ ({x,z,f} : Obj P) := by
  obtain ⟨I,sz,g,cl,i,rfl⟩ := a
  have small (i : I) : Packed κ (g i) := ⟨I,sz,g,cl,i,rfl⟩
  obtain ⟨e⟩ : Nonempty (I ↪ Index κ) := (le_def _ _).mp (sz.trans_eq (mk_ord_toType _).symm)
  have slots (j : Index κ) : Packed κ (slot P j) := by
    apply Packed.ground_packed inf
    exact (Ordinal.card_le_card j.toOrd.property.le).trans_eq (card_ord _)
  refine ⟨_,_,family_entry g i p,closed_transitive g cl p,explicit_cover g e p,?_⟩
  exact Packed.bag inf (small i) (Packed.of_family inf g sz small)
    (Packed.of_family inf _ sz (fun j => Packed.pair inf (small j) (slots (e j))))

theorem small_local {p : P} (inf : ℵ₀ ≤ κ) (h : (x ∈ᴮ domain κ P).atCond p) :
    ∀ q ≤ p, ∃ r ≤ q, ∃ w : Obj P, Packed κ w ∧ (x =ᴮ w).atCond r := by
  intro q l
  obtain ⟨r,k,j,e⟩ := (family_mem ..).mp h q l
  exact ⟨r,k,_,subtree inf j.name,e⟩


end Continuum.SmallName
end
