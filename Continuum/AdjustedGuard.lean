import Continuum.AdjustedDomain

/-! # The one-witness guard after a collapse, with only local collection -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.Preparation.Batch
open Cardinal Value SmallName SmallName.Internal bSet Language
open Language.Matrix (add)
variable {P : Type} [Preorder P] [Nonempty P] {κ μ ρ : Cardinal.{0}}
  {α : Type} {p : P} {x : Obj P}

theorem wider_omega (v : α → Obj P) (a : α) (inf : ℵ₀ ≤ κ) (m : Packed κ (v a)) :
    truth (Language.Matrix.omega a) v = v a =ᴮ ground P Ordinal.omega0 := by
  have bd : AntichainBound (max κ #P) P :=
    fun s _ => (mk_set_le s).trans (le_max_right _ _)
  apply truth_omega v a (inf.trans (le_max_left κ #P)) bd.collects
  obtain ⟨I,sz,g,h,i,e⟩ := m
  exact ⟨I,sz.trans (le_max_left _ _),g,h,i,e⟩

theorem packed_cover (inf : ℵ₀ ≤ μ) (le : κ ≤ μ)
    (hits : ∀ I : Type, #I ≤ μ → Nonempty (Hits P κ I))
    (x : Obj P) (a : Packed μ x) (p : P) :
    ∃ z f : Obj P, (x ∈ᴮ z).atCond p ∧ TransitiveAt z p ∧ CoveredAt κ z f p ∧
      Packed μ ({x,z,f} : Obj P) := by
  obtain ⟨I,sz,g,cl,i,rfl⟩ := a
  have small (i : I) : Packed μ (g i) := ⟨I,sz,g,cl,i,rfl⟩
  obtain ⟨h⟩ := hits _ sz
  have slots (j : Index κ) : Packed μ (slot P j) := by
    apply Packed.ground_packed inf
    exact (Ordinal.card_le_card j.toOrd.property.le).trans ((card_ord _).le.trans le)
  refine ⟨_,_,family_entry g i p,closed_transitive g cl p,h.covers g p,?_⟩
  refine Packed.bag inf (small i) (Packed.of_family inf g sz small) (Packed.of_members inf ?_ ?_)
  · change #(I × Index κ) ≤ μ
    rw [mk_prod,lift_id,lift_id,mk_ord_toType]
    exact (mul_le_mul' sz le).trans_eq (mul_eq_self inf)
  exact fun j => Packed.pair inf (small j.1) (slots j.2)

theorem guarded (v : α → Obj P) (φ : Existential α) (c : α) (k : v c = ground P κ.ord)
    (inf : ℵ₀ ≤ μ) (le : κ ≤ μ) (outer : μ ≤ ρ)
    (hits : ∀ I : Type, #I ≤ μ → Nonempty (Hits P κ I))
    (inner : CollectsAt μ P) (cap : CollectsAt ρ P) :
    cert ρ v (φ.fromSmall c) = cert μ v φ := by
  rw [← cert_eq_at _ (inf.trans outer) cap,← cert_eq_at _ inf inner]
  exact guard_by v φ c k inf (adjusted_size inf le inner hits)
    (packed_cover inf le hits) _ (fun _ a =>
      top_unique fun q _ => a.in_domain_at inf cap outer q)

end Continuum.Preparation.Batch
end
